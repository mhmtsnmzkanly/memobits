// Exercise two trusted installations without modifying either SDK or checkout.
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
const inventory = path.join(platform, "inventory");
const labels = ["previous", "current"];
const options = Object.fromEntries(labels.flatMap(label =>
    ["mb", "sdk"].map(part => [label + "-" + part, {type: "string"}])));
const {values} = parseArgs({options});
for (const key of Object.keys(options)) {
    assert(path.isAbsolute(values[key] || ""), "expected --" + key + " /absolute/path");
}
const {chromium} = require(require.resolve("playwright", {paths: [platform, __dirname]}));
const hash = bytes => createHash("sha256").update(bytes).digest("hex");
const read = (...parts) => fs.readFileSync(path.join(...parts));

function build(temp, label) {
    const bin = path.join(temp, label);
    const sdk = path.join(bin, "share/memobits/web");
    const mb = path.join(bin, process.platform === "win32" ? "mb.exe" : "mb");
    const source = path.join(bin, "inventory");
    const site = path.join(bin, "site");
    fs.mkdirSync(sdk, {recursive: true});
    fs.copyFileSync(values[label + "-mb"], mb);
    fs.cpSync(values[label + "-sdk"], sdk, {recursive: true, filter: file =>
        !["node_modules", "__pycache__", "target"].includes(path.basename(file))});
    fs.cpSync(inventory, source, {recursive: true});
    execFileSync(mb, ["build", "--web", "--project", source, "--output", site], {
        cwd: bin, timeout: 180000, stdio: ["ignore", "ignore", "inherit"]
    });
    const allowed = ["app.wasm", "app.web.json", "policy.json", "stock.txt"];
    const modules = fs.readdirSync(site).filter(name => name.endsWith(".mjs")).sort();
    for (const name of ["session.mjs", "worker.mjs", "host.mjs"]) assert(modules.includes(name));
    const files = new Map([...allowed, ...modules].map(name => [name, read(site, name)]));
    const guest = hash(files.get("app.wasm"));
    assert.equal(JSON.parse(files.get("app.web.json")).sha256, guest);
    assert.deepEqual(files.get("stock.txt"), Buffer.from([12, 0, 30, 0]));
    assert.deepEqual(JSON.parse(files.get("policy.json")), JSON.parse(read(inventory, "policy.json")));
    const host = Object.fromEntries(modules.map(name => [name, hash(files.get(name))]));
    return {files, hashes: {
        mb: hash(read(mb)), builder: hash(read(sdk, "platform/build.py")),
        guest, descriptor: hash(files.get("app.web.json")), policy: hash(files.get("policy.json")),
        host: hash(JSON.stringify(host)), modules: host
    }};
}

// Runs in a fresh Chromium context for every case. Import only the selected
// host, fetching the guest and descriptor independently from the writer.
async function exercise({writer, other, worker, mode}) {
    const {start} = await import("./session.mjs");
    const get = async (label, name) => {
        const response = await fetch("/" + label + "/" + name);
        if (!response.ok) throw Error("missing " + name);
        return response;
    };
    let bytes = await (await get(writer, "app.wasm")).arrayBuffer();
    const descriptor = await (await get(mode === "swapped" ? other : writer, "app.web.json")).json();
    const policy = await (await get(writer, "policy.json")).json();
    const digest = Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)),
        n => n.toString(16).padStart(2, "0")).join("");
    if (mode === "bad-digest") {
        descriptor.sha256 = (descriptor.sha256[0] === "0" ? "1" : "0") + descriptor.sha256.slice(1);
    }
    if (mode === "changed-guest") {
        // A valid empty custom section changes the digest without breaking the ABI.
        const changed = new Uint8Array(bytes.byteLength + 3);
        changed.set(new Uint8Array(bytes));
        changed.set([0, 1, 0], bytes.byteLength);
        if (!WebAssembly.validate(changed)) throw Error("invalid negative fixture");
        bytes = changed.buffer;
    }
    if (mode.startsWith("deny-")) policy.grants = policy.grants.filter(g => g !== mode.slice(5));
    const turns = [];
    let app, timer, failure, resolve, reject;
    const done = new Promise((ok, fail) => { resolve = ok; reject = fail; });
    // Worker initialization can report the same failure through both paths.
    done.catch(() => {});
    try {
        try {
            app = await start(bytes, descriptor, document.body, policy, {
                worker, timeoutMs: 5000, onError: reject,
                onResult(n) { turns.push(n); if (n !== 0) resolve(); }
            });
        } catch (error) {
            failure = error.message;
        }
        if (app) {
            timer = setTimeout(() => reject(Error("inventory timed out")), 10000);
            await done;
            app.close();
        }
    } finally {
        clearTimeout(timer);
        app?.close();
    }
    const databases = (await indexedDB.databases()).map(db => db.name);
    let stored = null;
    if (databases.includes("memobits:warehouse")) {
        const result = request => new Promise((ok, fail) => {
            request.onsuccess = () => ok(request.result);
            request.onerror = () => fail(request.error);
        });
        const db = await result(indexedDB.open("memobits:warehouse"));
        try {
            stored = Array.from(await result(db.transaction("values").objectStore("values").get(7)));
        } finally {
            db.close();
        }
    }
    return {digest, turns, failure, stats: app?.stats(), databases, stored};
}

async function check(browser, base, plan, builds, requests) {
    const {writer, host, worker, mode, other} = plan;
    const context = await browser.newContext({serviceWorkers: "block"});
    const errors = [];
    const before = requests.length;
    try {
        await context.route("**/*", route => {
            const url = new URL(route.request().url());
            if (url.origin === base) return route.continue();
            errors.push("non-loopback request");
            return route.abort();
        });
        const page = await context.newPage();
        page.on("pageerror", error => errors.push(error.message));
        const threads = [];
        page.on("worker", thread => threads.push(thread.url()));
        await page.goto(base + "/" + host + "/blank.html");
        const result = await page.evaluate(exercise, plan);
        const expected = builds[writer].hashes.guest;
        assert.equal(result.digest, expected);
        const mismatch = mode === "bad-digest" || mode === "changed-guest" ||
            (mode === "swapped" && expected !== builds[other].hashes.guest);
        const allowed = !mismatch && !mode.startsWith("deny-");
        if (mismatch) {
            assert.match(result.failure, /artifact differs from build descriptor/);
            assert.deepEqual(result.turns, []);
            assert.equal(result.stats, undefined);
        } else {
            assert.equal(result.failure, undefined);
            assert.deepEqual(result.turns, allowed ? [0, 0, 0, 0, 42] :
                mode === "deny-network" ? [0, 0, -1] : [0, 0, 0, -1]);
            assert.equal(result.stats.closed, true);
            assert.equal(result.stats.handles, 0);
            assert.equal(result.stats.queued, 0);
            assert.equal(result.stats.turns, result.turns.length);
        }
        assert.deepEqual(result.databases, allowed ? ["memobits:warehouse"] : []);
        assert.deepEqual(result.stored, allowed ? [12, 0, 30, 0] : null);
        assert.deepEqual(threads, worker ? [base + "/" + host + "/worker.mjs"] : []);
        for (let i = 0; i < 100 && page.workers().length; i++) await page.waitForTimeout(10);
        assert.equal(page.workers().length, 0);
        assert.deepEqual(errors, []);
        const stock = requests.slice(before);
        assert.deepEqual(stock, mismatch || mode === "deny-network" ? [] : ["/" + host + "/stock.txt"]);
        return {writer, host, execution: worker ? "worker" : "page", mode,
            rejected: mismatch, turns: result.turns, stockRequests: stock.length, stored: result.stored};
    } catch (error) {
        throw Error(JSON.stringify(plan), {cause: error});
    } finally {
        await context.close();
    }
}

async function main() {
    const temp = fs.mkdtempSync(path.join(os.tmpdir(), "mb-web-upgrade-"));
    let browser, server;
    try {
        const builds = Object.fromEntries(labels.map(label => [label, build(temp, label)]));
        const requests = [];
        server = http.createServer((req, res) => {
            const [, label, name] = req.url.split("/");
            const bytes = labels.includes(label) && builds[label].files.get(name);
            const blank = name === "blank.html";
            if (req.method !== "GET" || (!bytes && !blank)) return res.writeHead(404).end();
            if (name === "stock.txt") requests.push(req.url);
            res.writeHead(200, {
                "Content-Type": blank ? "text/html" : name.endsWith(".mjs") ? "text/javascript" : "application/octet-stream",
                "Cache-Control": "no-store",
                "Content-Security-Policy": "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'self'"
            });
            res.end(blank ? "<!doctype html><body></body>" : bytes);
        });
        server.listen(0, "127.0.0.1");
        await once(server, "listening");
        const base = "http://127.0.0.1:" + server.address().port;
        browser = await chromium.launch();
        const checks = [];
        for (const writer of labels) for (const host of labels) for (const worker of [false, true]) {
            const other = labels.find(label => label !== writer);
            for (const mode of ["allowed", "deny-network", "deny-storage", "swapped", "bad-digest", "changed-guest"]) {
                checks.push(await check(browser, base, {writer, host, worker, other, mode}, builds, requests));
            }
        }
        const previous = builds.previous.hashes, current = builds.current.hashes;
        console.log(JSON.stringify({schema: 1, chromium: browser.version(), previous, current,
            identicalHosts: previous.host === current.host, identicalGuests: previous.guest === current.guest, checks}));
    } finally {
        try {
            await browser?.close();
        } finally {
            server?.close();
            fs.rmSync(temp, {force: true, recursive: true});
        }
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
