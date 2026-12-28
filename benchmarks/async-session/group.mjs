import {createTaskGroup} from "../../crates/memobits-runner/web/task-group.mjs";

// Only this guest uses the compact three-stage timer encoding.
export function protocol(kind) {
    if (kind !== "tree" && kind !== "line") throw TypeError("Unknown root");
    return {
        start: kind, poll: "poll_" + kind, dispose: "cancel_" + kind,
        decode(code) {
            if (code === 1) return {kind: "yield"};
            if (code >= 110 && code < 140) {
                return {kind: "request", ticket: Math.floor((code - 100) / 10), value: code % 10};
            }
            if (code >= 1000) return {kind: "done", value: code - 1000};
            throw Error("Unexpected poll result " + code);
        },
    };
}

export async function timers(bytes, worker) {
    const group = createTaskGroup(bytes, {
        worker, maxRoots: 2, turnsPerTick: 1,
        onRequest({value, reply, signal}) {
            const timer = setTimeout(() => reply(value === 4 ? 38 : 2), value);
            signal.addEventListener("abort", () => clearTimeout(timer), {once: true});
        },
    });
    try {
        const tree = group.start(protocol("tree"));
        const line = group.start(protocol("line"));
        return await Promise.all([tree.result, line.result]);
    } finally { await group.close(); }
}
