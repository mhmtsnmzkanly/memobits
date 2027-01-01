import {openListSession} from "./sdk.mjs";
const el = id => document.getElementById(id);
const channel = new BroadcastChannel("depot");
const show = msg => { el("message").textContent = msg; };
function network() { el("network").textContent = navigator.onLine ? "● ONLINE" : "○ OFFLINE"; }
network();
addEventListener("online", network);
addEventListener("offline", network);

function request(req) {
    return new Promise((resolve, reject) => {
        req.onsuccess = () => resolve(req.result);
        req.onerror = () => reject(req.error);
    });
}
const open = indexedDB.open("depot", 1);
open.onupgradeneeded = () => open.result.createObjectStore("ledger");
const db = await request(open);
const read = () => request(db.transaction("ledger").objectStore("ledger").get(1));
async function save(data) {
    await new Promise((resolve, reject) => {
        const tx = db.transaction("ledger", "readwrite", {durability:"strict"});
        tx.oncomplete = resolve;
        tx.onabort = () => reject(tx.error);
        tx.objectStore("ledger").put(data, 1);
    });
    channel.postMessage("changed");
}
const session = await openListSession(await (await fetch("/ledger.wasm")).arrayBuffer());
function restore(data) {
    const words = data.rows.map(r => r[2]);
    for (const op of data.queue) words.push(op.product, op.amount);
    session.restore(Uint32Array.from(words));
}
function item(tag, text) {
    const n = document.createElement(tag);
    n.textContent = text;
    return n;
}
function render(data) {
    if (!data) return;
    restore(data);
    const index = el("product").selectedIndex;
    el("cards").replaceChildren();
    el("product").replaceChildren();
    for (const [id, name, confirmed] of data.rows) {
        const projected = session.query("available", id);
        const card = item("article", name);
        card.append(item("strong", projected === 4294967295 ? "Review" : projected),
                    item("small", confirmed + " CONFIRMED"));
        el("cards").append(card);
        el("product").append(new Option(name, id));
    }
    el("product").selectedIndex = Math.max(0,index);
    el("count").textContent = data.queue.length;
    const head = data.queue[0];
    const conflict = head && data.review?.reference === head.reference;
    el("review").hidden = !conflict;
    if (conflict) {
        el("reason").textContent = data.review.reason + " · " + head.reference;
        el("discard").onclick = () => {
            if (!confirm("Remove this local reservation after checking the server? This cannot undo a server order.")) return;
            perform(async latest => {
                if (latest.review?.token !== data.review.token || latest.queue[0]?.reference !== head.reference) {
                    return show("Ledger changed · Review again");
                }
                latest.queue.shift();
                delete latest.review;
                await save(latest);
                show("Removed local reservation · Sync to refresh");
            });
        };
    }
    el("orders").replaceChildren();
    for (const op of data.queue) {
        const row = item("li", data.rows[op.product-1][1]);
        row.title = op.reference;
        row.append(item("small", op.reference.slice(6,14)), item("b", "− " + op.amount));
        el("orders").append(row);
    }
}
async function exchange(op) {
    const response = await fetch(op ? "/order" : "/stock", {
        method: op ? "POST" : "GET", signal: AbortSignal.timeout(8000),
        ...(op && {headers:{"Content-Type":"application/json"}, body:JSON.stringify(op)})
    });
    if (op && response.status === 409) return {reason:(await response.json()).result};
    if (!response.ok) throw Error("Service unavailable");
    const {rows, result} = await response.json();
    if (!Array.isArray(rows) || rows.length !== 3 || !rows.every(([id,name,n], i) =>
        id === i + 1 && typeof name === "string" && Number.isInteger(n) && n >= 0 && n <= 1000000)
        || !(op ? ["accepted","replayed"].includes(result) : result === "read")) throw Error("Unexpected reply");
    return {rows,result};
}
async function sync(data) {
    const queue = data?.queue || [];
    let sent = 0, replay = 0;
    let confirmed = data?.rows;
    if (data?.review) await save({rows:confirmed, queue});
    do {
        const {rows,result,reason} = await exchange(queue[0]);
        if (reason) {
            const review = {reference:queue[0].reference, reason, token:crypto.randomUUID()};
            await save({rows:confirmed, queue, review});
            return show("Review required · " + reason + ". Order retained.");
        }
        if (!rows) throw Error("Unexpected reply");
        confirmed = rows;
        if (queue.length) { queue.shift(); sent++; }
        if (result === "replayed") replay++;
        await save({rows, queue});
    } while (queue.length);
    show(`Synced · ${sent} confirmed · ${replay} recovered`);
}
function perform(fn) {
    return navigator.locks.request("depot", async () => {
        el("add").disabled = el("sync").disabled = true;
        try { await fn(await read()); }
        catch (error) { show(error.message + " · Local changes remain on device."); }
        finally {
            const data = await read();
            render(data);
            el("sync").disabled = false;
            el("add").disabled = !data;
        }
    });
}
document.querySelector("form").onsubmit = e => {
    e.preventDefault();
    const product = Number(el("product").value), amount = el("amount").valueAsNumber;
    perform(async data => {
        restore(data);
        const code = session.query("admit",product,amount);
        if (code) return show(["","Review stock or quantity","Insufficient stock","Outbox full"][code]);
        data.queue.push({product,amount,reference:"local-" + crypto.randomUUID()});
        await save(data);
        show("Reserved locally · Sync to confirm");
    });
};
el("sync").onclick = () => perform(sync);
channel.onmessage = () => perform(() => show("Ledger updated in another tab"));
await navigator.serviceWorker.register("/offline.js");
await navigator.serviceWorker.ready;
await perform(data => data ? show("Saved ledger · Sync to refresh") : sync());
