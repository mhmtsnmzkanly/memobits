import {openListSession} from "./list-session.mjs";
import {convert} from "./client.mjs";
const $ = name => document.querySelector(name);
const context = $("canvas").getContext("2d");
const image = context.createImageData(320, 200);
const input = $("input"), play = $("#play"), save = $("#save"), status = $("#status");
let session, turn = 38, previous = 0, playing = !matchMedia("(prefers-reduced-motion)").matches;
const update = () => { play.textContent = playing ? "Pause" : "Play"; };
function draw() {
    session.step("frame", turn);
    const pixels = session.snapshot(0, 64000);
    image.data.set(new Uint8Array(pixels.buffer, pixels.byteOffset, pixels.byteLength));
    context.putImageData(image, 0, 0);
    input.value = turn;
    $("output").value = "TURN " + String(turn).padStart(3, "0");
}
function tick(time) {
    if (playing && time - previous >= 40) {
        previous = time;
        turn = (turn + 1) % 256;
        draw();
    }
    requestAnimationFrame(tick);
}
try {
    session = await openListSession(await (await fetch("render.wasm")).arrayBuffer());
    session.start("start");
    draw();
    update();
    status.textContent = "WASM · " + session.stats().pages + " PAGES";
    input.oninput = () => { playing = false; turn = Number(input.value); update(); draw(); };
    play.onclick = () => { playing = !playing; update(); };
    save.onclick = async () => {
        const current = turn;
        save.disabled = true;
        const bytes = new Uint8Array(image.data.length + 8);
        const header = new DataView(bytes.buffer);
        header.setUint32(0, 320);
        header.setUint32(4, 200);
        bytes.set(image.data, 8);
        try {
            const png = await convert("encode", bytes);
            const a = document.createElement("a");
            a.href = URL.createObjectURL(new Blob([png], {type:"image/png"}));
            a.download = "beacon-" + current + ".png";
            a.click();
            setTimeout(() => URL.revokeObjectURL(a.href), 1000);
            status.textContent = "SAVED · TURN " + current;
        } catch (e) { status.textContent = e.message; }
        finally { save.disabled = false; }
    };
    addEventListener("pagehide", event => { if (!event.persisted) session.close(); });
    requestAnimationFrame(tick);
} catch (e) { status.textContent = e.message; }
