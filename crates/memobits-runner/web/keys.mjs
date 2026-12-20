import {launch, frames} from "./host.mjs";

const canvas = document.querySelector("canvas");
const ctx = canvas.getContext("2d");
const status = document.querySelector("output");
const labels = "ASDFG";
let key = 0, owner, painted, previous, audio, oscillator, volume;

function paint(active) {
    if (painted === active) return;
    painted = active;
    ctx.clearRect(0, 0, canvas.width, canvas.height);
    ctx.textAlign = "center";
    for (let i = 0; i < labels.length; i++) {
        const x = 132 * i;
        ctx.fillStyle = active === i + 1 ? "#7de5ce" : "#f8f4e9";
        ctx.beginPath();
        ctx.roundRect(x + 4, 4, 124, 202, 16);
        ctx.fill();
        ctx.fillStyle = "#101724";
        ctx.font = "bold 32px system-ui";
        ctx.fillText(labels[i], x + 66, 105);
        ctx.font = "18px system-ui";
        ctx.fillText("CDEGA"[i], x + 66, 174);
    }
}

function tone(hz) {
    if (hz === previous) return;
    previous = hz;
    status.value = hz ? hz + " Hz" : "Ready";
    if (!audio) return;
    const time = audio.currentTime;
    if (hz) oscillator.frequency.setValueAtTime(hz, time);
    volume.gain.setTargetAtTime(hz ? 0.08 : 0, time, 0.008);
}

function press(id, note) {
    if (!audio) {
        audio = new AudioContext();
        oscillator = audio.createOscillator();
        volume = audio.createGain();
        volume.gain.value = 0;
        oscillator.connect(volume).connect(audio.destination);
        oscillator.start();
    }
    audio.resume().catch(error => { status.value = error.message; });
    owner = id;
    key = note;
}

function release(id) {
    if (id !== owner) return;
    key = 0;
    owner = undefined;
    tone(0);
}

try {
    const bytes = await (await fetch("keys.wasm")).arrayBuffer();
    const descriptor = await (await fetch("keys.web.json")).json();
    const step = await launch(bytes, descriptor, {
        allow: ["custom"], custom: {input: () => key, paint, tone},
    });
    const events = new AbortController();
    const listen = (target, event, fn) => target.addEventListener(event, fn, {signal: events.signal});
    listen(window, "keydown", e => {
        const note = labels.indexOf(e.key.toUpperCase()) + 1;
        if (note && !e.repeat && !e.metaKey && !e.ctrlKey && !e.altKey) press(e.code, note);
    });
    listen(window, "keyup", e => release(e.code));
    listen(canvas, "pointerdown", e => {
        canvas.setPointerCapture(e.pointerId);
        press(e.pointerId, Math.min(5, 1 + Math.floor(5 * e.offsetX / canvas.clientWidth)));
    });
    listen(canvas, "lostpointercapture", e => release(e.pointerId));
    listen(window, "blur", () => release(owner));
    listen(document, "visibilitychange", () => { if (document.hidden) release(owner); });
    const stop = frames(step, () => true, error => {
        dispose();
        status.value = error.message;
    });
    function dispose() {
        events.abort();
        stop();
        audio?.close();
    }
    listen(window, "pagehide", e => {
        if (e.persisted) release(owner);
        else dispose();
    });
} catch (error) {
    status.value = error.message;
}
