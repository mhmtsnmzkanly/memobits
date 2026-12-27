// Run against benchmarks/port-session compiled with --lib --core --session.
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {openListSession, openStateSession} from "./list-session.mjs";

const bytes = await readFile(process.argv[2]);
const module = await WebAssembly.compile(bytes);
const section = "memobits.session.interface";
const metadata = Buffer.from(WebAssembly.Module.customSections(module, section)[0]);
assert.equal(WebAssembly.Module.customSections(module, "memobits.package.interface").length, 0);
const open = image => openStateSession(image, {dispose:"dispose"});
await assert.rejects(openListSession(bytes));
await assert.rejects(openStateSession(bytes, {dispose:"waiting"}));
const start = bytes.indexOf(metadata);
assert.ok(start >= 0);
for (const change of [
    m => { m.format_version = 9; },
    m => { m.exports.find(e => e.alias === "dispose").signature.parameters[0].ty.align = 3; },
]) {
    const data = JSON.parse(metadata);
    change(data);
    const altered = Buffer.from(bytes);
    const replacement = Buffer.from(JSON.stringify(data));
    assert.equal(replacement.length, metadata.length);
    replacement.copy(altered, start);
    await assert.rejects(open(altered));
}
const session = await open(bytes);
session.start("start");
assert.throws(() => session.query("unload"), TypeError);
assert.throws(() => session.update("waiting"), TypeError);
assert.throws(() => session.step("dispose"), TypeError);
assert.throws(() => session.update("enqueue", -1, 5), TypeError);
assert.equal(session.query("waiting"), 0);
session.update("enqueue", 1, 4);
session.update("enqueue", 1, 8);
assert.equal(session.update("unload"), 4);
assert.equal(session.update("unload"), 8);
assert.equal(session.query("total", 1), 12);
// The fixture's two-page heap must eventually trap. An interrupted share
// cannot be retried or disposed through potentially inconsistent state.
assert.throws(() => {
    for (let i = 0; i < 20000; i++) session.update("enqueue", i, i);
}, WebAssembly.RuntimeError);
assert.throws(() => session.query("waiting"), /closed/);
session.close();
session.close();
console.log("Opaque session metadata, access, FIFO, map updates and exhaustion checks passed");
