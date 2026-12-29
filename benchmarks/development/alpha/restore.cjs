// A3. One disposable origin per run, one isolated board per execution mode.
"use strict";
const assert = require("node:assert/strict");
const {execFileSync} = require("node:child_process");
const {createHash} = require("node:crypto");
const {once} = require("node:events");
const fs = require("node:fs");
const http = require("node:http");
const os = require("node:os");
const path = require("node:path");
const {parseArgs} = require("node:util");
const platform = path.resolve(__dirname, "../../../crates/memobits-runner/platform");
const {chromium} = require(require.resolve("playwright", {paths: [platform, __dirname]}));
const labels = ["previous", "current"];
const options = Object.fromEntries(labels.flatMap(label =>
    ["mb", "sdk"].map(part => [label + "-" + part, {type: "string"}])));
const {values} = parseArgs({options});
for (const key of Object.keys(options)) assert(path.isAbsolute(values[key] || ""), "--" + key);
const hash = data => createHash("sha256").update(data).digest("hex");

function build(temp, label) {
    const cwd = path.join(temp, label);
    const sdk = path.join(cwd, "share/memobits/web");
    const mb = path.join(cwd, process.platform === "win32" ? "mb.exe" : "mb");
    const app = path.join(cwd, "app");
    const site = path.join(cwd, "site");
    fs.mkdirSync(sdk, {recursive: true});
    fs.copyFileSync(values[label + "-mb"], mb);
    fs.cpSync(values[label + "-sdk"], sdk, {recursive: true, filter: file =>
        !["node_modules", "__pycache__", "target"].includes(path.basename(file))});
    fs.cpSync(path.resolve(__dirname, "../dispatch-desk/app"), app, {recursive: true});
    execFileSync(mb, ["build", "--web", "--project", app, "--output", site],
        {cwd, timeout: 180000, stdio: ["ignore", "ignore", "inherit"]});
    const files = new Map();
    for (const name of fs.readdirSync(site).sort()) {
        if (name.endsWith(".mjs") || ["app.wasm", "app.web.json", "policy.json"].includes(name))
            files.set(name, fs.readFileSync(path.join(site, name)));
    }
    const guest = hash(files.get("app.wasm"));
    assert.equal(JSON.parse(files.get("app.web.json")).sha256, guest);
    assert.deepEqual(JSON.parse(files.get("policy.json")), JSON.parse(fs.readFileSync(path.join(app, "policy.json"))));
    const bundle = hash(JSON.stringify([...files].map(([name, data]) => [name, hash(data)])));
    return {files, hashes: {mb: hash(fs.readFileSync(mb)),
        builder: hash(fs.readFileSync(path.join(sdk, "platform/build.py"))), guest, bundle}};
}

// Read the committed value, or restore and read back within the same transaction.
async function record(page, backup) {
    return Buffer.from(await page.evaluate(bytes => new Promise((resolve, reject) => {
        const open = indexedDB.open("memobits:dispatch-desk");
        open.onerror = () => reject(open.error);
        open.onupgradeneeded = () => open.transaction.abort();
        open.onsuccess = () => {
            const db = open.result;
            const tx = db.transaction("values", bytes ? "readwrite" : "readonly");
            db.close();
            tx.onabort = () => reject(tx.error || Error("backup transaction aborted"));
            const store = tx.objectStore("values");
            if (bytes) store.put(new Uint8Array(bytes), 1);
            const get = store.get(1);
            tx.oncomplete = () => get.result instanceof Uint8Array
                ? resolve(Array.from(get.result)) : reject(Error("expected a saved board"));
        };
    }), backup && Array.from(backup)));
}

async function drill(browser, base, temp, builds, worker) {
    const execution = worker ? "worker" : "page";
    const context = await browser.newContext({serviceWorkers: "block"});
    const errors = [], launches = [];
    try {
        await context.route("**/*", route => {
            if (new URL(route.request().url()).origin === base) return route.continue();
            errors.push("external request");
            return route.abort();
        });
        const page = await context.newPage();
        page.setDefaultTimeout(15000);
        page.on("pageerror", e => errors.push(e.message));
        const see = text => page.getByText(text, {exact: true}).first().waitFor();
        const apply = page.getByRole("button", {name: "Apply"});
        const north = "#0001 North", south = "#0002 South";
        async function launch(label) {
            await page.goto(base + "/" + label + "/blank.html");
            const guest = await page.evaluate(async worker => {
                const {start} = await import("./session.mjs");
                const bytes = await (await fetch("./app.wasm")).arrayBuffer();
                const descriptor = await (await fetch("./app.web.json")).json();
                const policy = await (await fetch("./policy.json")).json();
                window.desk = await start(bytes, descriptor, document.body, policy,
                    {worker, timeoutMs: 5000, onError(e) { window.sessionError = String(e); }});
                return Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)),
                    n => n.toString(16).padStart(2, "0")).join("");
            }, worker);
            await see("Ready. Changes save in this browser.");
            assert.equal(guest, builds[label].hashes.guest);
            assert.deepEqual(page.workers().map(w => w.url()), worker ? [base + "/" + label + "/worker.mjs"] : []);
            launches.push({label, guest});
        }
        async function close() {
            const stats = await page.evaluate(() => {
                if (window.sessionError) throw Error(window.sessionError);
                window.desk.close();
                return window.desk.stats();
            });
            assert(stats.closed && stats.handles === 0 && stats.queued === 0);
            await page.goto(base + "/maintenance/blank.html");
        }
        async function select(n) {
            for (const name of ["Operation", "Slot"])
                await page.getByRole("combobox", {name}).selectOption(String(n));
        }
        const ui = async () => hash(await page.locator("body").innerText());
        const noSouth = async () => assert.equal(await page.getByText(south, {exact: true}).count(), 0);
        await launch("previous");
        await select(1);
        await apply.click();
        await see("Saved locally.");
        await see(north);
        await close();
        const saved = await record(page);
        assert.equal(saved.length, 51);
        const file = path.join(temp, execution + ".bin");
        fs.writeFileSync(file, saved, {flag: "wx", mode: 0o600});
        await launch("previous");
        await see(north);
        const baseline = await ui();
        await close();

        await launch("current");
        await see(north);
        await select(2);
        await page.evaluate(() => {
            const put = IDBObjectStore.prototype.put;
            IDBObjectStore.prototype.put = function (...args) {
                const request = put.apply(this, args);
                if (this.transaction.db.name === "memobits:dispatch-desk" && this.name === "values" && args[1] === 1) {
                    IDBObjectStore.prototype.put = put;
                    this.transaction.abort();
                    window.aborted = true;
                }
                return request;
            };
        });
        await apply.click();
        await see("Save failed. Check browser storage and retry.");
        assert.equal(await page.evaluate(() => window.aborted), true);
        await see(north);
        await noSouth();
        const afterAbort = await record(page);
        assert.deepEqual(afterAbort, saved);
        await apply.click();
        await see("Saved locally.");
        await see(south);
        await close();
        const changed = await record(page);
        assert.notDeepEqual(changed, saved);

        // Application rollback alone must still see the changed persistent board.
        await launch("previous");
        await see(south);
        const changedUI = await ui();
        assert.notEqual(changedUI, baseline);
        await close();
        const backup = fs.readFileSync(file);
        assert.equal(hash(backup), hash(saved));
        assert.deepEqual(await record(page, backup), saved);
        await launch("previous");
        await see(north);
        await noSouth();
        const restoredUI = await ui();
        assert.equal(restoredUI, baseline);
        await close();
        const restored = await record(page);
        assert.deepEqual(restored, saved);
        assert.deepEqual(errors, []);
        return {execution, launches, backupBytes: saved.length, abortedWrite: true,
            data: {backup: hash(backup), afterAbort: hash(afterAbort), changed: hash(changed), restored: hash(restored)},
            ui: {baseline, changed: changedUI, restored: restoredUI}, closedSessions: launches.length};
    } finally {
        await context.close();
    }
}

async function main() {
    const temp = fs.mkdtempSync(path.join(os.tmpdir(), "mb-restore-"));
    let server, browser;
    try {
        const builds = Object.fromEntries(labels.map(label => [label, build(temp, label)]));
        server = http.createServer((req, res) => {
            const [, label, name] = req.url.split("/");
            const blank = name === "blank.html";
            const data = labels.includes(label) && builds[label].files.get(name);
            if (req.method !== "GET" || (!blank && !data)) return res.writeHead(404).end();
            res.writeHead(200, {"Cache-Control": "no-store",
                "Content-Type": blank ? "text/html" : name.endsWith(".mjs") ? "text/javascript" : "application/octet-stream",
                "Content-Security-Policy": "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'self'"});
            res.end(blank ? "<!doctype html><body></body>" : data);
        });
        server.listen(0, "127.0.0.1");
        await once(server, "listening");
        const base = "http://127.0.0.1:" + server.address().port;
        browser = await chromium.launch();
        const checks = [];
        for (const worker of [false, true]) checks.push(await drill(browser, base, temp, builds, worker));
        const previous = builds.previous.hashes, current = builds.current.hashes;
        console.log(JSON.stringify({schema: 1, chromium: browser.version(), previous, current,
            identicalBundles: previous.bundle === current.bundle, checks}));
    } finally {
        try { await browser?.close(); } finally {
            server?.close();
            fs.rmSync(temp, {recursive: true, force: true});
        }
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
