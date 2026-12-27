import * as ui from "./ui.mjs";
import * as services from "./services.mjs";
import * as graphics from "./graphics.mjs";
import * as system from "./system.mjs";
import * as gpu from "./gpu.mjs";
import * as advanced from "./advanced.mjs";
import {install as installAudio} from "./audio.mjs";
const MAX = 1048576;
const i32 = (n) => Number.isInteger(n) && n >= -2147483648 && n <= 2147483647;
// Check all six wire fields. Array.every skips missing elements.
export function validCommandArgs(args) {
    if (!Array.isArray(args) || args.length !== 6) return false;
    for (let i = 0; i < 6; i++) {
        if (!Object.hasOwn(args, i) || !i32(args[i])) return false;
    }
    return true;
}

function payload(text, bytes) {
    if (typeof text !== "string" || new TextEncoder().encode(text).length > MAX) throw 2;
    if (
        bytes !== undefined &&
        (!(bytes instanceof Uint8Array) || bytes.byteLength > MAX || (text.length && bytes.length))
    )
        throw 2;
}
export function createBroker(root, policy = {}, emitEventObject = () => {}, hostServices = {}) {
    const p = structuredClone(policy),
        grants = new Set(p.grants || []),
        handles = new Map(),
        ac = new AbortController();
    let closed = false;
    function need(g) {
        if (closed || !grants.has(g)) throw 1;
    }
    function node(id, kind) {
        const n = handles.get(id);
        if (!n || (kind && n.kind !== kind)) throw 2;
        return n;
    }
    function release(id) {
        const pending = [id];
        // Walk iteratively so deep UI trees cannot exhaust the JavaScript stack.
        for (const child of pending) {
            for (const nested of node(child).children) pending.push(nested);
        }
        for (let i = pending.length - 1; i >= 0; i--) {
            const n = handles.get(pending[i]);
            if (n) dispose(pending[i], n);
        }
    }
    function dispose(id, n) {
        handles.get(n.parent)?.children.delete(id);
        for (const fn of [...n.disposers]) {
            try {
                fn();
            } catch {}
        }
        handles.delete(id);
        try {
            n.cleanup();
        } catch {
        } finally {
            n.el?.remove?.();
        }
    }
    function add(id, parent, kind, el, cleanup = () => {}) {
        if (!i32(id) || id <= 0 || handles.has(id)) throw 2;
        const limit = p.limits?.handles ?? 1024;
        if (!Number.isInteger(limit) || limit < 1 || limit > 4096 || handles.size >= limit) throw 4;
        const parentNode = parent === 0 ? null : node(parent);
        if (
            parentNode &&
            ![
                "box",
                "form",
                "list",
                "item",
                "table",
                "row",
                "cell",
                "select",
                "component",
            ].includes(parentNode.kind)
        )
            throw 2;
        const container = parentNode?.el || root;
        // Off-DOM surfaces still occupy a normal session handle.
        if (kind !== "canvas-layer") container.appendChild(el);
        handles.set(id, { parent, kind, el, cleanup, children: new Set(), disposers: new Set() });
        parentNode?.children.add(id);
    }
    function emit(kind, id, status = 0, text = "", bytes = undefined, x = 0, y = 0) {
        if (closed) return;
        try {
            if (![kind, id, status, x, y].every(i32)) throw 2;
            payload(text, bytes);
            // Give the receiver sole ownership of an exact snapshot. A subclass
            // can override slice to alias caller, shared or guest storage.
            const snapshot = bytes === undefined ? undefined : new Uint8Array(bytes);
            emitEventObject({ kind, id, status, text, bytes: snapshot, x, y });
        } catch {
            /* Reject malformed host events. */
        }
    }
    function onRelease(n, fn) {
        n.disposers.add(fn);
        return () => n.disposers.delete(fn);
    }
    const ctx = { root, hostServices, policy: p, need, node, add, release, onRelease, emit, signal: ac.signal };
    const modules = [
        ui.install(ctx),
        services.install(ctx),
        graphics.install(ctx),
        system.install(ctx),
        gpu.install(ctx),
        advanced.install(ctx),
        installAudio(ctx),
    ];
    function command(req = {}) {
        let id = 0;
        try {
            const { op, args, text = "", bytes } = req;
            if (Array.isArray(args) && i32(args[0])) id = args[0];
            if (closed) throw 1;
            if (!i32(op) || !validCommandArgs(args)) throw 2;
            payload(text, bytes);
            const index = op >= 700 && op < 710 ? 6 : op >= 500 && op < 600 ? 4 : op >= 600 && op < 700 ? 5 : Math.floor(op / 100);
            if (index < 0 || index >= modules.length) throw 2;
            return modules[index].command(op, args, text, bytes);
        } catch (error) {
            const status = [1, 2, 3, 4].includes(error) ? error : 3;
            emit(3, id, status);
            return -status;
        }
    }
    return {
        command,
        close() {
            if (closed) return;
            closed = true;
            ac.abort();
            for (const mod of modules) {
                try {
                    mod.close?.();
                } catch {}
            }
            for (const id of [...handles.keys()])
                if (handles.has(id)) {
                    try {
                        release(id);
                    } catch {}
                }
        },
        stats() {
            return { closed, handles: handles.size };
        },
    };
}
