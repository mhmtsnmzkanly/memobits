const invalid = () => {
    throw 2;
};
const denied = () => {
    throw 1;
};
const tags = [
    null,
    "div",
    "button",
    "span",
    "input",
    "input",
    "form",
    "select",
    "option",
    "textarea",
    "table",
    "tr",
    "td",
    "ul",
    "li",
    "img",
    "a",
];
const kinds = [
    null,
    "box",
    "button",
    "text",
    "input",
    "checkbox",
    "form",
    "select",
    "option",
    "textarea",
    "table",
    "row",
    "cell",
    "list",
    "item",
    "image",
    "link",
];
const parents = new Set(["box", "form", "list", "item", "table", "row", "cell", "select", "component"]);
const styles = [
    ["display", ["block", "inline", "flex", "grid", "none"]],
    ["flexDirection", ["row", "column", "row-reverse", "column-reverse"]],
    ["justifyContent", ["start", "center", "end", "space-between", "space-around"]],
    ["alignItems", ["start", "center", "end", "stretch"]],
    [
        "gridTemplateColumns",
        [
            ...Array.from({ length: 12 }, (_, i) => `repeat(${i + 1}, minmax(0, 1fr))`),
            "repeat(auto-fit, minmax(min(200px, 100%), 1fr))",
        ],
    ],
    ["width", "size"],
    ["height", "size"],
    ["padding", "size"],
    ["margin", "size"],
    ["gap", "size"],
    ["color", "color"],
    ["backgroundColor", "color"],
    ["fontSize", "size"],
    ["borderRadius", "size"],
    ["opacity", "opacity"],
    ["maxWidth", "size"],
    ["animation", "animation"],
    ["flexWrap", ["nowrap", "wrap", "wrap-reverse"]],
];
const colors = [
    "transparent",
    "black",
    "white",
    "red",
    "green",
    "blue",
    "gray",
    "orange",
    "purple",
    "navy",
    "teal",
    "yellow",
];
const animations = ["none", "mb-ui-fade 250ms ease", "mb-ui-fade 500ms ease"];
export function install(ctx) {
    const listeners = new Map();
    const owned = new Set();
    let sheet;
    const ensure = () => ctx.need("ui");
    function uiNode(id, kind) {
        if (!owned.has(id)) invalid();
        return ctx.node(id, kind);
    }
    function element(id, kind) {
        return uiNode(id, kind).el;
    }
    function content(el, kind, s) {
        if (["input", "checkbox", "textarea", "select"].includes(kind)) el.value = s;
        else if (["box", "form", "table", "row", "list", "select"].includes(kind)) invalid();
        else el.textContent = s;
    }
    function command(op, args, text = "", bytes) {
        ensure();
        if (new TextEncoder().encode(text).length > 16384) throw 4;
        const [id, parent, c, d, e, f] = args;
        if (op >= 1 && op <= 16) {
            if (!Number.isInteger(id) || id <= 0) invalid();
            const pk =
                parent === 0
                    ? null
                    : owned.has(parent)
                      ? uiNode(parent).kind
                      : ctx.node(parent, "component").kind;
            if (pk && !parents.has(pk)) invalid();
            const required = { 8: "select", 11: "table", 12: "row", 14: "list" }[op];
            if (
                (required && pk !== required) ||
                (pk === "select" && op !== 8) ||
                (pk === "table" && op !== 11) ||
                (pk === "row" && op !== 12) ||
                (pk === "list" && op !== 14)
            )
                invalid();
            const kind = kinds[op];
            if (op === 15 || op === 16) {
                ctx.need(op === 15 ? "ui.image" : "ui.link");
                // Resource references are policy names, never caller-supplied URLs.
                const map = op === 15 ? ctx.policy.images : ctx.policy.links;
                const target = map && Object.hasOwn(map, text) ? map[text] : null;
                if (typeof target !== "string") denied();
                const url = new URL(target, location.href);
                if (
                    url.origin !== location.origin ||
                    url.username ||
                    url.password ||
                    !["http:", "https:"].includes(url.protocol)
                )
                    denied();
                const el = document.createElement(tags[op]);
                if (op === 15) {
                    el.src = url.href;
                    el.alt = "";
                } else {
                    el.href = url.href;
                    el.textContent = text;
                }
                ctx.add(id, parent, kind, el, () => {
                    owned.delete(id);
                    listeners.get(id)?.();
                    listeners.delete(id);
                    if (kind === "image") el.removeAttribute("src");
                    if (kind === "link") el.removeAttribute("href");
                });
                owned.add(id);
                return 0;
            }
            const el = document.createElement(tags[op]);
            if (op === 2) el.type = "button";
            if (op === 4) {
                el.type = "text";
                el.maxLength = 16384;
            }
            if (op === 9) el.maxLength = 16384;
            if (op === 5) {
                el.type = "checkbox";
                el.checked = !!c;
            }
            if (op === 6) el.addEventListener("submit", (ev) => ev.preventDefault());
            if (op === 8) {
                el.value = String(c);
                el.textContent = text;
            } else if (![1, 5, 6, 7, 10, 11, 13].includes(op)) {
                if ([4, 9].includes(op)) el.value = text;
                else el.textContent = text;
            }
            ctx.add(id, parent, kind, el, () => {
                owned.delete(id);
                const dispose = listeners.get(id);
                if (dispose) dispose();
                listeners.delete(id);
            });
            owned.add(id);
            return 0;
        }
        if (op === 20) {
            const n = uiNode(id);
            if (["item", "cell"].includes(n.kind) && n.el.children.length) invalid();
            content(n.el, n.kind, text);
            return 0;
        }
        if (op === 21) {
            const el = element(id),
                spec = styles[c];
            if (!spec) invalid();
            let value;
            if (Array.isArray(spec[1])) value = spec[1][d];
            else if (spec[1] === "size") {
                if (d < -100 || d > 4096) invalid();
                value = d < 0 ? -d + "%" : d + "px";
            } else if (spec[1] === "color") value = colors[d];
            else if (spec[1] === "opacity") {
                if (d < 0 || d > 100) invalid();
                value = String(d / 100);
            } else if (spec[1] === "animation") {
                value = animations[d];
                if (!sheet) {
                    sheet = document.createElement("style");
                    sheet.textContent = "@keyframes mb-ui-fade { from { opacity: 0 } to { opacity: 1 } }";
                    ctx.root.appendChild(sheet);
                }
            }
            if (value === undefined) invalid();
            el.style[spec[0]] = value;
            return 0;
        }
        if (op === 22) {
            const n = uiNode(id),
                el = n.el;
            if (c === 0) {
                if (!["button", "input", "checkbox", "textarea", "select"].includes(n.kind)) invalid();
                el.disabled = !!d;
            } else if (c === 1) {
                if (n.kind !== "checkbox") invalid();
                el.checked = !!d;
            } else if (c === 2) {
                if (n.kind !== "option") invalid();
                el.selected = !!d;
            } else if (c === 3) {
                if (n.kind !== "form") invalid();
                el.noValidate = !!d;
            } else if (c === 4) el.setAttribute("aria-label", text);
            else if (c === 5) {
                if (n.kind !== "input" && n.kind !== "textarea") invalid();
                el.placeholder = text;
            } else if (c === 6) {
                if (n.kind !== "button") invalid();
                el.type = d ? "submit" : "button";
            } else if (c === 7) el.draggable = !!d;
            else if (c === 8) {
                if (d < 1 || d > 12) invalid();
                el.style.display = "grid";
                el.style.gridTemplateColumns = `repeat(${d}, minmax(0, 1fr))`;
            } else if (c === 9 && n.kind === "text") el.setAttribute("role", "status");
            else if (c === 10 && n.kind === "button") n.lockOnClick = !!d;
            else invalid();
            return 0;
        }
        if (op === 23) {
            const el = element(id);
            if (c < 0 || c > 8191) invalid();
            if (listeners.has(id)) listeners.get(id)();
            const handlers = [];
            const dragover = (ev) => ev.preventDefault();
            if (c & 128) {
                el.addEventListener("dragover", dragover);
                handlers.push(() => el.removeEventListener("dragover", dragover));
            }
            const specs = [
                ["click", 10],
                ["input", 11],
                ["change", 12],
                ["submit", 13],
                ["keydown", 14],
                ["pointerdown", 15],
                ["touchstart", 16],
                ["drop", 17],
                ["dragstart", 18],
                ["pointermove", 19],
                ["pointerup", 20],
                ["keyup", 21],
                ["dragend", 22],
            ];
            specs.forEach(([name, k], i) => {
                if (!(c & (1 << i))) return;
                const handler = (ev) => {
                    if (name === "click" && uiNode(id).lockOnClick) {
                        if (el.disabled) return;
                        el.disabled = true;
                    }
                    if (name === "submit" || name === "drop") ev.preventDefault();
                    const p = ev.touches?.[0] || ev;
                    if (name === "drop" && !ev.dataTransfer?.types.includes("application/x-memobits-ui"))
                        return;
                    if (name === "dragstart")
                        ev.dataTransfer?.setData("application/x-memobits-ui", String(id));
                    const val =
                        name === "keydown" || name === "keyup"
                            ? ev.key
                            : name === "drop"
                              ? ev.dataTransfer?.getData("application/x-memobits-ui") || ""
                              : el.type === "checkbox"
                                ? String(el.checked)
                                : "value" in el
                                  ? String(el.value)
                                  : "";
                    if (new TextEncoder().encode(val).length > 16384) {
                        ctx.emit(3, id, 4);
                        return;
                    }
                    ctx.emit(
                        k,
                        id,
                        0,
                        val,
                        undefined,
                        Math.round(p.clientX || 0),
                        Math.round(p.clientY || 0),
                    );
                };
                el.addEventListener(name, handler);
                handlers.push(() => el.removeEventListener(name, handler));
            });
            listeners.set(id, () => handlers.forEach((fn) => fn()));
            return 0;
        }
        if (op === 24) {
            uiNode(id);
            ctx.release(id);
            return 0;
        }
        if (op === 25) {
            element(id).focus();
            return 0;
        }
        if (op === 26) {
            const el = element(id, "select");
            el.value = text;
            return 0;
        }
        invalid();
    }
    return {
        command,
        close() {
            for (const dispose of listeners.values()) dispose();
            listeners.clear();
            sheet?.remove();
        },
    };
}
