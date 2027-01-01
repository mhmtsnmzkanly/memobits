const {chromium} = require("playwright");
const assert = require("node:assert/strict");
const [url,port,tmp] = process.argv.slice(2);
const backend = "http://127.0.0.1:" + port;
async function run() {
    const launch = () => chromium.launchPersistentContext(tmp + "/profile", {viewport:{width:1160,height:840}});
    let ctx = await launch();
    try {
        const start = async () => {
            const page = await ctx.newPage();
            page.setDefaultTimeout(7000);
            page.on("pageerror", e => console.error(e));
            await page.goto(url);
            await page.waitForSelector("#add:enabled");
            return page;
        };
        let p = await start();
        const status = str => p.locator("#message").filter({hasText:str}).waitFor();
        const add = async (product, amount, msg="Reserved") => {
            await p.selectOption("#product", String(product));
            await p.fill("#amount", String(amount));
            await p.click("#add");
            await status(msg);
            await p.waitForSelector("#add:enabled");
        };
        const queue = () => p.evaluate(async () => {
            const db = await new Promise(ok => {
                const req = indexedDB.open("depot");
                req.onsuccess = () => ok(req.result);
            });
            return new Promise(ok => {
                const req = db.transaction("ledger").objectStore("ledger").get(1);
                req.onsuccess = () => ok(req.result.queue);
            });
        });
        const post = async op => (await fetch(backend+"/orders", {method:"POST",
            headers:{"Content-Type":"application/json"},body:JSON.stringify(op)})).status;
        await ctx.setOffline(true);
        await add(1, 7);
        await add(1, 94,"Insufficient");
        await add(2, 11);
        await add(3, 3);
        await p.locator("#count").filter({hasText:"3"}).waitFor();
        assert.equal((await queue()).length,3);
        await ctx.close();
        ctx = await launch();
        await ctx.setOffline(true);
        p = await start();
        const ops = await queue();
        assert.equal(ops.length,3);
        assert.deepEqual(await p.locator("#cards strong").allTextContents(), ["93","39","17"]);
        if (process.env.DEPOT_SCREENSHOT) await p.screenshot({path:process.env.DEPOT_SCREENSHOT,fullPage:true});
        await p.click("#sync");
        await status("remain on device");
        assert.deepEqual(await queue(),ops);
        assert.equal(await post(ops[0]),200);
        await ctx.setOffline(false);
        await p.click("#sync");
        await status("3 confirmed · 1 recovered");
        await p.waitForSelector("#add:enabled");
        assert.deepEqual(await queue(),[]);
        assert.deepEqual(await p.locator("#cards strong").allTextContents(), ["93","39","17"]);
        const req = await fetch(url+"order",{method:"POST",headers:{"Content-Type":"application/json",
            Origin:"https://unrelated.invalid"}, body:JSON.stringify(ops[0])});
        assert.equal(req.status,403);
        await add(3,17);
        const waiting = await queue();
        const adjust = async amount => {
            const response = await fetch(backend+"/adjustments", {method:"POST",
                headers:{"Content-Type":"application/json"},
                body:JSON.stringify({reference:"adjust-"+amount,product:3,amount})});
            assert.equal(response.status,200);
        };
        await adjust(-1);
        await p.click("#sync");
        await status("insufficient stock");
        assert.deepEqual(await queue(),waiting);
        await adjust(1);
        await p.click("#sync");
        await status("1 confirmed");
        await p.waitForSelector("#add:enabled");
        assert.deepEqual(await queue(),[]);
        await add(1,1);
        const [op] = await queue();
        assert.equal(await post({...op,amount:2}),200);
        await p.click("#sync");
        await status("identity conflict");
        assert.deepEqual(await queue(),[op]);
        await p.locator("#discard").waitFor();
        if (process.env.DEPOT_REVIEW) await p.screenshot({path:process.env.DEPOT_REVIEW,fullPage:true});
        p.once("dialog", d => d.dismiss());
        await p.click("#discard");
        assert.deepEqual(await queue(),[op]);
        p.once("dialog", d => d.accept());
        await p.click("#discard");
        await status("Removed local");
        assert.deepEqual(await queue(),[]);
        await p.click("#sync");
        await status("Synced");
        await p.waitForSelector("#add:enabled");
        const other = await start();
        await Promise.all([p,other].map(async tab => {
            await tab.selectOption("#product", "1");
            await tab.fill("#amount", "70");
        }));
        await Promise.all([p.click("#add"),other.click("#add")]);
        for (const tab of [p,other]) {
            await tab.locator("#count").filter({hasText:"1"}).waitFor();
            await tab.waitForSelector("#add:enabled");
            assert.equal(await tab.locator("#cards strong").first().textContent(),"21");
        }
        assert.equal((await queue()).length,1);
        const rows = (await (await fetch(backend+"/orders")).json()).rows;
        assert.equal(rows.length,5);
        console.log("Chromium",ctx.browser().version(),"offline restart, refusal, recovery, reference conflict and origin passed");
    } finally { await ctx.close(); }
}
run().catch(e => {console.error(e); process.exitCode=1});
