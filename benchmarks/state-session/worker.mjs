// Exercise the same adapter in a dedicated Worker. Only a copied range leaves it.
import {openListSession} from "./sdk.mjs";

const image = await (await fetch("./fixture.wasm")).arrayBuffer();
const s = await openListSession(image);
try {
    s.start("start", 2048);
    s.step("step", 5);
    const sample = s.snapshot(10, 2);
    self.postMessage(sample, [sample.buffer]);
    if (sample.buffer.byteLength || s.query("peek", 10) !== 15) {
        throw Error("Transfer changed the guest owner");
    }
    s.step("resize", 400000);
    if (s.query("peek", 399999) !== 399999) throw Error("Stale view after growth");
    const stats = s.stats();
    if (stats.bytesRead !== 8 || stats.bytesWritten !== 0) throw Error("Transfer volume");
    self.postMessage(stats);
} finally {
    s.close();
}
