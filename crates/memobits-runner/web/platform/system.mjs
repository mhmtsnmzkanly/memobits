// Browser services with explicit grants. No permission requests occur at install.
export function install(ctx) {
    const timers = new Map(),
        notices = new Map(),
        values = new Map(),
        bindings = new Map(),
        components = new Map();
    let closed = false,
        route = 0,
        listening = false,
        pending = 0;
    const initialHash = location.hash;
    const encoder = new TextEncoder();
    const id = (n) => {
        if (!Number.isInteger(n) || n <= 0) throw 2;
        return n;
    };
    const key = (n) => {
        if (!Number.isInteger(n) || n < 0 || n > 65535) throw 2;
        return n;
    };
    const small = (s) => {
        if (encoder.encode(s).length > 4096) throw 4;
        return s;
    };
    const emit = (kind, n, status = 0, text = "") => {
        if (!closed) ctx.emit(kind, n, status, text);
    };
    function cancel(n) {
        const t = timers.get(n);
        if (!t) throw 2;
        if (t.frame) cancelAnimationFrame(t.handle);
        else if (t.repeat) clearInterval(t.handle);
        else clearTimeout(t.handle);
        timers.delete(n);
    }
    function timer(n, ms, repeat, frame = false) {
        ctx.need("timer");
        id(n);
        if (timers.has(n)) throw 2;
        if (timers.size >= 64) throw 4;
        if (!frame && (ms < 10 || ms > 86400000 || ![0, 1].includes(repeat))) throw 2;
        const fire = () => {
            if (!repeat) timers.delete(n);
            emit(frame ? 51 : 50, n);
        };
        const handle = frame
            ? requestAnimationFrame(fire)
            : repeat
              ? setInterval(fire, ms)
              : setTimeout(fire, ms);
        timers.set(n, { handle, repeat, frame });
    }
    function routePolicy() {
        ctx.need("routing");
        const p = ctx.policy.routing;
        if (
            !p ||
            typeof p.scope !== "string" ||
            !/^[a-zA-Z0-9_-]{1,32}$/.test(p.scope) ||
            !Array.isArray(p.routes) ||
            p.routes.length > 128 ||
            !p.routes.every((n) => Number.isInteger(n) && n >= 0 && n <= 65535)
        )
            throw 1;
        return p;
    }
    function syncRoute(silent = false) {
        try {
            const p = routePolicy(),
                prefix = "#mb-" + p.scope + "-";
            if (!location.hash.startsWith(prefix)) {
                if (location.hash === initialHash && p.routes.includes(0) && route !== 0) {
                    route = 0;
                    if (!silent) emit(55, 0);
                }
                return;
            }
            const tail = location.hash.slice(prefix.length);
            if (!/^(0|[1-9][0-9]{0,4})$/.test(tail)) return;
            const n = Number(tail);
            if (p.routes.includes(n) && n !== route) {
                route = n;
                if (!silent) emit(55, n);
            }
        } catch {}
    }
    const routeChanged = () => syncRoute();
    function subscribe() {
        routePolicy();
        if (!listening) {
            window.addEventListener("popstate", routeChanged);
            window.addEventListener("hashchange", routeChanged);
            listening = true;
            syncRoute(true);
        }
    }
    function target(n) {
        ctx.need("ui");
        const node = ctx.node(n);
        if (!["text", "button", "input", "textarea", "component"].includes(node.kind)) throw 2;
        if (node.kind === "component") {
            const header = components.get(n);
            if (!header) throw 2;
            return {
                node,
                set: (s) => {
                    header.textContent = s;
                },
            };
        }
        if (["input", "textarea"].includes(node.kind))
            return {
                node,
                set: (s) => {
                    node.el.value = s;
                },
            };
        if (node.el.children.length) throw 2;
        return {
            node,
            set: (s) => {
                node.el.textContent = s;
            },
        };
    }
    function unbind(token) {
        const binding = bindings.get(token);
        if (!binding) return;
        binding.dispose();
        bindings.delete(token);
    }
    function update(k, s) {
        for (const [token, b] of [...bindings]) {
            if (b.key !== k) continue;
            try {
                const t = target(b.id);
                if (t.node !== b.node) throw 2;
                t.set(s);
            } catch {
                unbind(token);
            }
        }
    }
    function asynchronous(promise, ok, fail) {
        pending++;
        promise.then(ok, fail).finally(() => pending--);
    }
    function capacity() {
        if (pending >= 16) throw 4;
    }
    function command(op, args, text = "") {
        const [a, b, c] = args;
        switch (op) {
            case 300:
                timer(a, b, c);
                break;
            case 301:
                ctx.need("timer");
                cancel(a);
                break;
            case 302:
                timer(a, 0, 0, true);
                break;
            case 303: {
                ctx.need("clipboard");
                id(a);
                if (!navigator.clipboard?.readText) throw 1;
                capacity();
                asynchronous(
                    navigator.clipboard.readText(),
                    (s) => {
                        if (encoder.encode(s).length > 4096) emit(52, a, 4);
                        else emit(52, a, 0, s);
                    },
                    () => emit(52, a, 1),
                );
                break;
            }
            case 304:
                ctx.need("clipboard");
                id(a);
                small(text);
                if (!navigator.clipboard?.writeText) throw 1;
                capacity();
                asynchronous(
                    navigator.clipboard.writeText(text),
                    () => emit(52, a),
                    () => emit(52, a, 1),
                );
                break;
            case 305:
                ctx.need("notifications");
                id(a);
                if (
                    typeof Notification === "undefined" ||
                    ctx.policy.allowNotificationPrompt !== true ||
                    !navigator.userActivation?.isActive
                )
                    throw 1;
                // Browsers may require transient user activation for this explicit call.
                capacity();
                asynchronous(
                    Notification.requestPermission(),
                    (p) => emit(53, a, p === "granted" ? 0 : 1),
                    () => emit(53, a, 1),
                );
                break;
            case 306: {
                ctx.need("notifications");
                id(a);
                small(text);
                if (typeof Notification === "undefined" || Notification.permission !== "granted") throw 1;
                if (notices.has(a)) throw 2;
                if (notices.size >= 16) throw 4;
                const n = new Notification(text);
                notices.set(a, n);
                n.onclick = () => emit(54, a);
                n.onclose = () => notices.delete(a);
                n.onerror = () => {
                    notices.delete(a);
                    emit(54, a, 3);
                };
                break;
            }
            case 307: {
                ctx.need("notifications");
                const n = notices.get(a);
                if (!n) throw 2;
                notices.delete(a);
                n.onclose = null;
                n.close();
                break;
            }
            case 310: {
                const p = routePolicy();
                if (!p.routes.includes(a)) throw 1;
                subscribe();
                const url = new URL(location.href);
                url.hash = "mb-" + p.scope + "-" + a;
                history.pushState(history.state, "", url);
                route = a;
                emit(55, a);
                break;
            }
            case 311:
                subscribe();
                emit(55, route);
                break;
            case 320: {
                ctx.need("state");
                key(a);
                small(text);
                if (!values.has(a) && values.size >= 128) throw 4;
                values.set(a, text);
                update(a, text);
                break;
            }
            case 321:
                ctx.need("state");
                id(a);
                key(b);
                emit(56, a, values.has(b) ? 0 : 5, values.get(b) ?? "");
                break;
            case 322: {
                ctx.need("state");
                key(a);
                id(b);
                const t = target(b),
                    token = a + ":" + b;
                if (!bindings.has(token) && bindings.size >= 256) throw 4;
                unbind(token);
                const dispose = ctx.onRelease(t.node, () => unbind(token));
                bindings.set(token, { key: a, id: b, node: t.node, dispose });
                if (values.has(a)) t.set(values.get(a));
                break;
            }
            case 323:
                ctx.need("state");
                key(a);
                id(b);
                unbind(a + ":" + b);
                break;
            case 324:
                ctx.need("state");
                key(a);
                values.delete(a);
                update(a, "");
                break;
            case 330: {
                ctx.need("components");
                id(a);
                small(text);
                if (b !== 0 && !["box", "form", "item", "cell"].includes(ctx.node(b).kind)) throw 2;
                const el = document.createElement("div"),
                    header = document.createElement("span");
                header.textContent = text;
                el.appendChild(header);
                ctx.add(a, b, "component", el, () => components.delete(a));
                components.set(a, header);
                break;
            }
            case 331:
                ctx.need("components");
                if (!components.has(a)) throw 2;
                components.get(a).textContent = small(text);
                break;
            case 332:
                ctx.need("components");
                if (!components.has(a)) throw 2;
                ctx.release(a);
                break;
            default:
                throw 2;
        }
        return 0;
    }
    function close() {
        closed = true;
        for (const n of [...timers.keys()]) cancel(n);
        for (const n of notices.values()) {
            n.onclick = null;
            n.onclose = null;
            n.onerror = null;
            n.close();
        }
        notices.clear();
        values.clear();
        for (const token of [...bindings.keys()]) unbind(token);
        if (listening) {
            window.removeEventListener("popstate", routeChanged);
            window.removeEventListener("hashchange", routeChanged);
        }
        // The broker releases all component handles after module close.
    }
    return { command, close };
}
