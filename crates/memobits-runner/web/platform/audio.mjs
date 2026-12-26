// Short Web Audio effects. Never retain or expose a guest memory view.
export function install(ctx) {
    let audio;
    const voices = new Map();
    let starts = [];
    function finish(v, status) {
        if (voices.get(v.id) !== v) return;
        voices.delete(v.id);
        clearTimeout(v.timer);
        v.source.onended = null;
        try { v.source.stop(); } catch {}
        v.source.disconnect();
        v.gain.disconnect();
        if (status !== undefined) ctx.emit(2, v.id, status);
    }
    function command(op, [id, hz, ms, level, shape, reserved], text, bytes) {
        ctx.need("audio");
        if (id < 1 || reserved || text || bytes?.length) throw 2;
        if (op === 701) {
            if (!voices.has(id)) throw 2;
            finish(voices.get(id), 0);
            return 0;
        }
        if (op !== 700 || voices.has(id) || hz < 40 || hz > 8000 ||
            ms < 20 || ms > 5000 || level < 1 || level > 100 || shape < 0 || shape > 2) throw 2;
        const now = performance.now();
        starts = starts.filter(t => now - t < 1000);
        if (voices.size >= 8 || starts.length >= 32) throw 4;
        if (!globalThis.AudioContext) throw 3;
        starts.push(now);
        audio ??= new AudioContext();
        const v = {id, source: audio.createOscillator(), gain: audio.createGain()};
        voices.set(id, v);
        v.timer = setTimeout(() => finish(v, 3), ms + 2000);
        try {
            v.source.type = ["sine", "triangle", "square"][shape];
            v.source.frequency.value = hz;
            v.source.connect(v.gain).connect(audio.destination);
            v.source.onended = () => finish(v, 0);
            audio.resume().then(() => {
                if (voices.get(id) !== v) return;
                const start = audio.currentTime, end = start + ms / 1000;
                const gain = v.gain.gain;
                gain.setValueAtTime(0, start);
                gain.linearRampToValueAtTime(level / 1000, start + 0.005);
                gain.setValueAtTime(level / 1000, end - 0.01);
                gain.linearRampToValueAtTime(0, end);
                v.source.start(start);
                v.source.stop(end);
            }).catch(() => finish(v, 3));
        } catch { finish(v, 3); }
        return 0;
    }
    return {
        command,
        close() {
            for (const voice of voices.values()) finish(voice);
            if (audio) void audio.close().catch(() => {});
        },
    };
}
