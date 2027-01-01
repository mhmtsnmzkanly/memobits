// Exercise the published static site and the local terminal, including recovery.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {spawnSync} = require("node:child_process");
const {chromium} = require("playwright");
const dir = path.resolve(__dirname, "../target/site");
const cli = path.resolve(__dirname, "mini.mjs");

async function check() {
    const {openCompiler} = await import("../target/site/runtime.mjs");
    const compiler = await openCompiler(fs.readFileSync(path.join(dir,"compiler.wasm")));
    const compile = text => compiler.run(new TextEncoder().encode(text));
    try {
        const plain = await compile("R 42;");
        assert.equal(plain.value,42);
        for (const text of ["I 0 { Rubbish } R 42;", "R 1/0;", "R 2147483647+1;"]) {
            const result = await compile(text);
            assert.ok(result.status > 0);
            assert.equal(result.wasm, undefined);
        }
        for (const text of ["I 0 { a=1/0; } R 42;", "W 2-2 { W 1 {} } R 42;",
                            "I 4<3 { a=z; } R 42;", "R 6*7;"]) {
            assert.deepEqual((await compile(text)).wasm, plain.wasm);
        }
        for (const [text, expected] of [
            ["W 0 {} I 1 {W 0 {} a=3;} R a;", 3],
            ["F f(x){R x+y;} y=5; R f(f(32));",42],
            ["L a[2];a[1]=a[1]+4;R a[1];",4],
            ["R 0-2147483647-1;",-2147483648],
            ["T s=\"abc\"; S p{x,y}; p.x=s[1]; R p.x;",98],
            ["a=0;W a<7 {I a<5 {a=a+1;} a=a+1;}R a;",7],
        ]) assert.equal((await compile(text)).value, expected);
        const loop = await compile("a=0; W a<42 {a=a+1;}R a;");
        assert.equal(loop.value,42);
        assert.ok(loop.wasm.length > plain.wasm.length);
    } finally { compiler.close(); }
    const repl = spawnSync(process.execPath,[cli],{encoding:"utf8",timeout:10000,
        input:"a=7;\nR a*6;\na=1/0;\nR a;\n:reset\nR a;\n:quit\n"});
    assert.equal(repl.status,0);
    assert.equal(repl.stdout,"42\n7\n");
    assert.match(repl.stderr,/Division by zero.*\nUninitialized variable/);
    const browser = await chromium.launch();
    try {
        const context = await browser.newContext();
        await context.route("**/*", route => {
            const url = new URL(route.request().url());
            const name = url.pathname.slice(1) || "index.html";
            const type = {"index.html":"text/html", "screen.css":"text/css",
                "compiler.wasm":"application/wasm", "app.mjs":"text/javascript",
                "worker.mjs":"text/javascript", "runtime.mjs":"text/javascript",
                "list-session.mjs":"text/javascript"}[name];
            if (!type || url.origin !== "https://mini.invalid") return route.abort();
            return route.fulfill({path:path.join(dir,name),contentType:type});
        });
        const page = await context.newPage();
        const errors = [];
        page.on("pageerror", e=>errors.push(e.message));
        await page.goto("https://mini.invalid/");
        const result = n => page.waitForFunction(n=>document.querySelector("#value").textContent===String(n),n);
        await result(385);
        if (process.argv[2]) await page.screenshot({path:process.argv[2], fullPage:true});
        const download = page.waitForEvent("download");
        await page.click("#save");
        const bytes = fs.readFileSync(await (await download).path());
        const {instance} = await WebAssembly.instantiate(bytes);
        assert.equal(instance.exports.main(),385);
        for (const [index,n] of [[1,720],[2,42]]) {
            await page.selectOption("#example",{index});
            await result(n);
        }
        await page.selectOption("#example",{index:3});
        await page.getByText(/Instruction budget/).waitFor();
        assert.equal(await page.isDisabled("#save"),true);
        await page.fill("#source","R 2-5;");
        await page.press("#source","Control+Enter");
        await result(-3);
        await page.fill("#source","R 6;");
        assert.equal(await page.isDisabled("#save"),true);
        await page.evaluate(()=>{const b=document.querySelector("#run");b.click();b.click();});
        await page.getByText("Cancelled").waitFor();
        await page.click("#run");
        await result(6);
        assert.deepEqual(errors,[]);
        console.log(browser.version(),"VM, Wasm, folding, dead branches, REPL, Worker cancellation, download and recovery passed");
    } finally { await browser.close(); }
}
check().catch(error=>{console.error(error);process.exitCode=1;});
