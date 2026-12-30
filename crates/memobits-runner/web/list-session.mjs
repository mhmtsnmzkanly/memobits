// Trusted, standalone Memobits Core libraries only. No raw instance, pointer
// or alias into guest memory crosses this adapter's public boundary.
const arrays = new Map([["u8", Uint8Array], ["u32", Uint32Array], ["f64", Float64Array]]);
const scalars = new Set(["u32", "i32", "f32", "f64"]);
const headerSize = 8, descriptorSize = 12, maxPayload = 256 * 1024 * 1024;
// Internal Worker adapter entry point. Returns owned copies only.
export const workerFill = Symbol("workerFill");
export const workerQuery = Symbol("workerQuery");

function accepts(type, value) {
    if (!Number.isFinite(value)) return false;
    if (type === "f64") return true;
    if (type === "f32") return Number.isFinite(Math.fround(value));
    if (!Number.isInteger(value)) return false;
    if (type === "i32") return value >= -2147483648 && value <= 2147483647;
    return type === "u32" && value >= 0 && value <= 4294967295;
}

function acceptsScalars(params, args) {
    for (let i = 0; i < args.length; i++) {
        if (params[i].access !== "owned" || !accepts(params[i].ty, args[i])) return false;
    }
    return true;
}

// Avoid growing the rest array for the common scalar arities. The validated
// trailing descriptor addresses are internal to this synchronous invocation.
function invokeList(fn, args, input, output) {
    if (input && output) {
        switch (args.length) {
            case 0: return fn(input, output);
            case 1: return fn(args[0], input, output);
            case 2: return fn(args[0], args[1], input, output);
            case 3: return fn(args[0], args[1], args[2], input, output);
        }
    }
    if (input) args.push(input);
    if (output) args.push(output);
    return fn(...args);
}

function signatures(module, dispose) {
    if (WebAssembly.Module.imports(module).length) throw Error("Expected a standalone library");
    const sections = WebAssembly.Module.customSections(module, "memobits.package.interface");
    const sessions = WebAssembly.Module.customSections(module, "memobits.session.interface");
    if (sessions.length && !dispose) throw TypeError("Session requires a state disposer");
    if (sections.length + sessions.length !== 1) throw Error("Missing or ambiguous package interface");
    const iface = JSON.parse(new TextDecoder("utf-8", {fatal:true}).decode(sections[0] ?? sessions[0]));
    if (iface.format_version !== (sessions.length ? 1 : 12) || !Array.isArray(iface.exports)) {
        throw Error("Unsupported package interface");
    }
    const result = new Map();
    for (const {alias, signature} of iface.exports) {
        if (typeof alias !== "string" || alias.startsWith("__") || result.has(alias)) {
            throw Error("Invalid library export");
        }
        result.set(alias, signature);
    }
    return {types:result, root:dispose && stateContract(iface, result, dispose, sessions.length === 1)};
}

// Use the consuming destructor to identify one nominal root. Only inline
// storage is measured here. Nested allocations never cross into JS.
function stateContract(iface, types, dispose, opaque) {
    const drop = types.get(dispose);
    const param = drop?.parameters?.[0];
    if (drop?.parameters?.length !== 1 || param.access !== "owned" ||
        !(drop.result === null || scalars.has(drop.result))) {
        throw TypeError("Expected a consuming state disposer");
    }
    const root = param.ty;
    if (opaque) {
        const {owner, size, align} = root ?? {};
        if (!Number.isSafeInteger(owner) || owner < 0 || ![1, 2, 4, 8].includes(align) ||
            !Number.isSafeInteger(size) || size < 1 || size > maxPayload || size % align) {
            throw TypeError("Invalid session owner");
        }
        const same = ty => ty?.owner === owner && ty.size === size && ty.align === align;
        return {dispose, same, size, align};
    }
    if (!root?.list && !root?.record) throw TypeError("Expected a record or list owner");

    const records = new Map();
    for (const entry of iface.types ?? []) {
        const key = nominal(entry);
        if (records.has(key)) throw TypeError("Duplicate record layout");
        records.set(key, entry);
    }
    function nominal(ref) {
        if (typeof ref.module !== "string" || typeof ref.name !== "string" || !ref.name) {
            throw TypeError("Invalid nominal type");
        }
        return JSON.stringify([ref.module, ref.name]);
    }
    function same(ty) {
        let expected = root;
        while (expected?.list) {
            if (!ty?.list) return false;
            expected = expected.list;
            ty = ty.list;
        }
        if (expected?.record) {
            return expected.record.module === ty?.record?.module && expected.record.name === ty.record.name;
        }
        return expected === ty;
    }
    // Confirm the canonical inline extent before allocating the two owner
    // cells. Numeric list elements and strings live behind guest descriptors.
    const widths = new Map([
        ["bool", 1], ["u8", 1], ["i8", 1], ["u16", 2], ["i16", 2],
        ["char", 4], ["u32", 4], ["i32", 4], ["f32", 4],
        ["u64", 8], ["i64", 8], ["f64", 8],
    ]);
    const roundUp = (n, a) => Math.ceil(n / a) * a;
    const checked = new Map();
    function layout(ty) {
        if (widths.has(ty)) return [widths.get(ty), widths.get(ty)];
        if (ty === "string") return [descriptorSize, 4];
        if (ty?.list) {
            let leaf = ty, depth = 0;
            while (leaf?.list) {
                if (++depth > 16) throw TypeError("Unsupported list depth");
                leaf = leaf.list;
            }
            if (leaf?.record) {
                const row = records.get(nominal(leaf.record));
                if (!row?.fields?.every(f => f.public === true)) {
                    throw TypeError("Unsupported row layout");
                }
                layout(leaf);
            } else if (!widths.has(leaf) && leaf !== "string") {
                throw TypeError("Unsupported list element");
            }
            return [descriptorSize, 4];
        }
        if (ty?.array) {
            const {element, length} = ty.array;
            const [stride, align] = layout(element);
            if (!Number.isSafeInteger(length) || length <= 0 || length * stride > maxPayload) {
                throw TypeError("Invalid fixed array layout");
            }
            return [stride * length, align];
        }
        if (!ty?.record) throw TypeError("Unsupported inline state type");
        const key = nominal(ty.record);
        const record = records.get(key);
        if (!record?.fields?.length || checked.get(key) === null) throw TypeError("Invalid record");
        if (checked.has(key)) return checked.get(key);
        checked.set(key, null);
        let offset = 0, align = 1;
        for (const field of record.fields) {
            const [size, fieldAlign] = layout(field.ty);
            offset = roundUp(offset, fieldAlign);
            if (offset !== field.offset) throw TypeError("Invalid state field offset");
            offset += size;
            align = Math.max(align, fieldAlign);
        }
        if (record.align !== align || record.size !== roundUp(offset, align) ||
            !record.size || record.size > maxPayload) throw TypeError("Invalid state layout");
        checked.set(key, [record.size, align]);
        return checked.get(key);
    }
    const [size, align] = layout(root);
    return {dispose, same, size, align};
}

export async function openListSession(bytes, {maxBytes = maxPayload} = {}) {
    return open(bytes, maxBytes, null);
}

export async function openStateSession(bytes, {dispose, maxBytes = maxPayload} = {}) {
    if (typeof dispose !== "string" || !dispose) throw TypeError("Missing state disposer");
    return open(bytes, maxBytes, dispose);
}

async function open(bytes, maxBytes, dispose) {
    if (!Number.isSafeInteger(maxBytes) || maxBytes < 1 || maxBytes > maxPayload) {
        throw RangeError("Invalid payload limit");
    }
    if (new Uint8Array(new Uint32Array([1]).buffer)[0] !== 1) throw Error("Little endian required");
    const module = await WebAssembly.compile(bytes);
    const {types, root} = signatures(module, dispose);
    return bind((await WebAssembly.instantiate(module)).exports, types, maxBytes, root);
}

function bind(w, types, maxBytes, root) {
    let memory = w.__memobits_package_memory_v1;
    if (!(memory instanceof WebAssembly.Memory) || !(memory.buffer instanceof ArrayBuffer) ||
        w.__memobits_package_release_v1?.length !== 1 || w.__memobits_package_reserve_v1?.length !== 1) {
        throw Error("Missing package memory or allocator");
    }
    let current = null, busy = false, calls = 0, bytesRead = 0, bytesWritten = 0;
    let restoreAllocations = 0, restoreReuses = 0;

    // Capacity is measured in bytes. Even f64 payloads only require 4-byte
    // alignment. Do not retain views across reserve, release or guest calls.
    function allocation(header, bytes, view = new DataView(memory.buffer)) {
        const ptr = header + headerSize;
        if (!header || header % 4 || ptr > memory.buffer.byteLength) throw Error("Invalid allocation");
        const end = ptr + view.getUint32(header, true);
        if (ptr + bytes > end || end > 0xffffffff || end > memory.buffer.byteLength) {
            throw Error("Invalid allocation capacity");
        }
        return {header, ptr, end};
    }
    function reserve(bytes) {
        return allocation(w.__memobits_package_reserve_v1(bytes) >>> 0, bytes);
    }
    function distinct(a, b) {
        if (a.header && b?.header && a.header < b.end && b.header < a.end) {
            throw Error("Overlapping allocations");
        }
    }
    function release(block) {
        if (block?.header) w.__memobits_package_release_v1(block.header);
    }
    // Scratch owns two independent descriptor cells, never the lists they describe.
    const stateBytes = root ? 2 * root.size + root.align - 1 : 0;
    const scratch = reserve(2 * descriptorSize + stateBytes);
    const input = scratch.ptr, output = input + descriptorSize;
    function readResult(Type, borrowed) {
        const view = new DataView(memory.buffer);
        const ptr = view.getUint32(output, true);
        const length = view.getUint32(output + 4, true);
        const header = view.getUint32(output + 8, true);
        const size = length * Type.BYTES_PER_ELEMENT;
        if (size > maxBytes) throw RangeError("List result exceeds payload limit");
        if (!header && !ptr && !length) return {Type, ptr, length, header};
        const block = allocation(header, size, view);
        if (ptr !== block.ptr) throw Error("Invalid list address");
        distinct(block, scratch);
        if (borrowed) distinct(block, current);
        return {header, ptr, end:block.end, Type, length};
    }
    function read(list, offset, bytes) {
        const ptr = list.ptr + offset * list.Type.BYTES_PER_ELEMENT;
        bytes.set(new Uint8Array(memory.buffer, ptr, bytes.byteLength));
        bytesRead += bytes.byteLength;
    }
    function copy(list, offset, count) {
        const result = new list.Type(count);
        read(list, offset, new Uint8Array(result.buffer));
        return result;
    }
    function ready() {
        if (!w || busy) throw Error("Session closed or busy");
    }
    function retire() {
        current = memory = w = null;
    }
    // After guest entry a trap may leave ownership indeterminate. Never
    // attempt rollback or reuse of the instance in that case.
    function execute(operation) {
        busy = true;
        try {
            return operation();
        } catch (error) {
            retire();
            throw error;
        } finally {
            busy = false;
        }
    }
    function invoke(kind, name, args, destination) {
        ready();
        const init = kind === "start", borrowed = kind === "query";
        if (init ? current : !current) throw Error("Invalid list session state");
        const signature = types.get(name);
        const params = signature?.parameters;
        const result = signature?.result;
        const Type = arrays.get(result?.list);
        const last = params?.at(-1);
        if (!params || params.length !== args.length + Number(!init) ||
            !acceptsScalars(params, args) ||
            (!init && (last.access !== (borrowed ? "borrow" : "owned") ||
                arrays.get(last.ty?.list) !== current.Type)) ||
            (!Type && !(borrowed && scalars.has(result))) ||
            (destination && destination.Type !== Type) ||
            (kind === "step" && Type !== current.Type) ||
            typeof w[name] !== "function" || w[name].length !== params.length + Number(!!Type)) {
            throw TypeError("Unexpected export signature or argument");
        }
        return execute(() => {
            const cells = new Uint32Array(memory.buffer, input, 6);
            if (!init) {
                cells[0] = current.ptr;
                cells[1] = current.length;
                cells[2] = current.header;
            }
            if (Type) cells[3] = cells[4] = cells[5] = 0;
            // An owned transition consumes the old allocation on entry. The
            // new owner may have the very same address, or a different one.
            if (!borrowed) current = null;
            calls++;
            const scalar = invokeList(w[name], args, init ? 0 : input, Type ? output : 0);
            if (!Type) return result === "u32" ? scalar >>> 0 : scalar;
            const next = readResult(Type, borrowed);
            if (!borrowed) {
                current = next;
                return;
            }
            return takeList(next, destination);
        });
    }
    function takeList(next, destination) {
        const Type = next.Type;
        if (destination) {
            const length = next.length * Type.BYTES_PER_ELEMENT;
            const fits = length <= destination.bytes.byteLength;
            if (fits) read(next, 0, destination.bytes.subarray(0, length));
            release(next);
            return fits ? next.length : -1;
        }
        const value = copy(next, 0, next.length);
        release(next);
        return value;
    }
    function range(offset, count) {
        ready();
        if (!current) throw Error("No active list");
        if (!Number.isSafeInteger(offset) || offset < 0 || offset > current.length) {
            throw RangeError("Invalid list offset");
        }
        if (count === undefined) count = current.length - offset;
        if (!Number.isSafeInteger(count) || count < 0 || count > current.length - offset) {
            throw RangeError("Invalid list count");
        }
        return count;
    }
    function snapshot(offset = 0, count) {
        const length = range(offset, count);
        return copy(current, offset, length);
    }
    function checkedView(value, expected = current?.Type) {
        ready();
        const Type = inputTypes.get(typedName.call(value));
        if (!Type || (expected && expected !== Type)) throw TypeError("Incompatible list");
        // A fixed-length view can become out of bounds after a buffer shrink.
        // Its reported length would otherwise look like a valid empty restore.
        typed.values.call(value);
        const buffer = typedBuffer.call(value);
        privateByteLength.call(buffer); // Brand check also rejects disguised shared buffers.
        return {Type, bytes:new Uint8Array(buffer, typedOffset.call(value), typedBytes.call(value))};
    }
    function queryInto(destination, name, args, call) {
        const view = checkedView(destination, null);
        const count = call("query", name, args, view);
        // The borrower has returned and its result has already been released.
        if (count < 0) throw RangeError("Query destination too small");
        return count;
    }
    function readInto(destination, offset = 0) {
        const {Type, bytes} = checkedView(destination);
        range(offset, bytes.byteLength / Type.BYTES_PER_ELEMENT);
        read(current, offset, bytes);
        return destination;
    }
    function restore(value) {
        const {Type, bytes:source} = checkedView(value);
        if (source.byteLength > maxBytes) throw RangeError("List input exceeds payload limit");
        execute(() => {
            const size = source.byteLength;
            // Numeric elements own no resources. We exclusively own the old
            // block and have validated the entire source before overwriting it.
            if (size && current?.header && size <= current.end - current.ptr) {
                new Uint8Array(memory.buffer, current.ptr, size).set(source);
                current.length = size / Type.BYTES_PER_ELEMENT;
                restoreReuses++;
                bytesWritten += size;
                return;
            }
            const next = size ? reserve(size) : {ptr:0, header:0};
            if (size) restoreAllocations++;
            distinct(next, scratch);
            distinct(next, current);
            new Uint8Array(memory.buffer, next.ptr, size).set(source);
            bytesWritten += size;
            release(current);
            current = {...next, Type, length:size / Type.BYTES_PER_ELEMENT};
        });
    }
    function close() {
        if (!w) return;
        ready();
        execute(() => {
            release(current);
            release(scratch);
            retire();
        });
    }
    function bindState() {
        if (typeof w[root.dispose] !== "function" || w[root.dispose].length !== 1) {
            throw TypeError("Invalid state disposer");
        }
        // Keep old and new roots disjoint. The allocator guarantees four-byte
        // alignment, but a record containing f64 may require eight.
        let owner = Math.ceil((output + descriptorSize) / root.align) * root.align;
        let next = owner + root.size;
        let live = false;

        function call(kind, name, args, view, workerCopy = false) {
            ready();
            const load = kind === "load", init = kind === "start" || load;
            if (live === init) throw Error("Invalid state session lifecycle");
            const transition = init || kind === "step";
            const query = kind === "query";
            const signature = types.get(name);
            const params = signature?.parameters;
            const last = params?.at(-1);
            const result = signature?.result;
            const Type = arrays.get(result?.list);
            const access = query ? "borrow" : kind === "update" ? "share" : "owned";
            if (!params || params.length !== args.length + Number(kind !== "start") ||
                !acceptsScalars(params, args) ||
                (last && kind !== "start" && (last.access !== access ||
                    (load ? arrays.get(last.ty?.list) !== view.Type : !root.same(last.ty)))) ||
                (transition ? !root.same(result) :
                    !(scalars.has(result) || (query ? Type : result === null))) ||
                (query && view && view.Type !== Type) ||
                typeof w[name] !== "function" ||
                w[name].length !== params.length + Number(transition || !!Type)) {
                throw TypeError("Unexpected state signature or argument");
            }
            return execute(() => {
                if (load) {
                    const size = view.bytes.byteLength;
                    const block = size ? reserve(size) : {ptr:0, header:0};
                    distinct(block, scratch);
                    new Uint8Array(memory.buffer, block.ptr, size).set(view.bytes);
                    new Uint32Array(memory.buffer, input, 3).set([
                        block.ptr, size / view.Type.BYTES_PER_ELEMENT, block.header,
                    ]);
                    bytesWritten += size;
                    args.push(input);
                } else if (!init) {
                    args.push(owner);
                }
                if (transition) {
                    new Uint8Array(memory.buffer, next, root.size).fill(0);
                    args.push(next);
                    live = false;
                } else if (Type) {
                    new Uint32Array(memory.buffer, output, 3).fill(0);
                    args.push(output);
                }
                calls++;
                const value = w[name](...args);
                if (transition) {
                    [owner, next] = [next, owner];
                    live = true;
                    return;
                }
                if (Type) return takeList(readResult(Type, false), workerCopy ? undefined : view);
                return result === "u32" ? value >>> 0 : value;
            });
        }
        function load(name, value, ...args) {
            const view = checkedView(value);
            if (view.bytes.byteLength > maxBytes) throw RangeError("State input exceeds payload limit");
            call("load", name, args, view);
        }
        // A borrowed owner and an independent fixed array have disjoint
        // lifetimes. The guest cannot resize or retain this scalar array.
        let projection = null, projectionAllocations = 0;
        function fillInto(destination, name, ...args) {
            const view = checkedView(destination);
            const signature = types.get(name);
            const params = signature?.parameters;
            const state = params?.at(-2), dest = params?.at(-1);
            const array = dest?.ty?.array;
            if (!live || signature?.result !== "u32" || params?.length !== args.length + 2 ||
                !acceptsScalars(params, args) ||
                state?.access !== "borrow" || !root.same(state.ty) || dest?.access !== "share" ||
                !array || arrays.get(array.element) !== view.Type ||
                !Number.isSafeInteger(array.length) || array.length < 1 ||
                typeof w[name] !== "function" || w[name].length !== params.length) {
                throw TypeError("Unexpected projection signature or argument");
            }
            const width = view.Type.BYTES_PER_ELEMENT;
            const size = array.length * width;
            if (size > maxBytes || size > view.bytes.byteLength) {
                throw RangeError("Projection exceeds destination or payload limit");
            }
            return execute(() => {
                if (!projection || projection.size < size) {
                    release(projection);
                    const block = reserve(size + 7);
                    distinct(block, scratch);
                    projection = {...block, size, ptr:Math.ceil(block.ptr / 8) * 8};
                    projectionAllocations++;
                }
                // A share parameter can read before writing. Never expose
                // previous results or allocator contents to that read.
                new Uint8Array(memory.buffer, projection.ptr, size).fill(0);
                calls++;
                const count = w[name](...args, owner, projection.ptr) >>> 0;
                if (count > array.length) throw RangeError("Invalid projection length");
                read({...projection, Type:view.Type}, 0, view.bytes.subarray(0, count * width));
                return count;
            });
        }
        function workerProjection(kind, capacity, name, ...args) {
            const Type = arrays.get(kind);
            const array = types.get(name)?.parameters?.at(-1)?.ty?.array;
            const length = array?.length;
            if (!Type || !Number.isSafeInteger(capacity) || capacity < 0 ||
                array?.element !== kind || !Number.isSafeInteger(length) || length < 1 || length > capacity ||
                length * Type.BYTES_PER_ELEMENT > maxBytes) {
                throw RangeError("Invalid projection capacity");
            }
            const dest = new Type(length);
            const count = fillInto(dest, name, ...args);
            return dest.slice(0, count);
        }
        function close() {
            if (!w) return;
            ready();
            execute(() => {
                if (live) {
                    live = false;
                    w[root.dispose](owner);
                }
                release(projection);
                release(scratch);
                retire();
            });
        }
        return Object.freeze({
            start: (name, ...args) => call("start", name, args),
            load,
            step: (name, ...args) => call("step", name, args),
            update: (name, ...args) => call("update", name, args),
            query: (name, ...args) => call("query", name, args),
            queryInto: (dest, name, ...args) => queryInto(dest, name, args, call),
            fillInto,
            [workerFill]: workerProjection,
            [workerQuery]: (kind, name, ...args) => {
                const Type = arrays.get(kind);
                if (!Type) throw TypeError("Incompatible query destination");
                return call("query", name, args, {Type}, true);
            },
            stats() {
                ready();
                return {pages:memory.buffer.byteLength / 65536, calls, bytesRead, bytesWritten, projectionAllocations};
            },
            close,
        });
    }
    if (root) return bindState();
    return Object.freeze({
        start: (name, ...args) => invoke("start", name, args),
        step: (name, ...args) => invoke("step", name, args),
        query: (name, ...args) => invoke("query", name, args),
        queryInto: (dest, name, ...args) => queryInto(dest, name, args, invoke),
        snapshot, readInto, restore, close,
        stats() {
            ready();
            return {pages:memory.buffer.byteLength / 65536, length:current?.length ?? 0,
                calls, bytesRead, bytesWritten, restoreAllocations, restoreReuses};
        },
    });
}

// Read intrinsic slots, ignoring an input's own constructor and getters.
const typed = Object.getPrototypeOf(Uint8Array.prototype);
const typedName = Object.getOwnPropertyDescriptor(typed, Symbol.toStringTag).get;
const typedBuffer = Object.getOwnPropertyDescriptor(typed, "buffer").get;
const typedOffset = Object.getOwnPropertyDescriptor(typed, "byteOffset").get;
const typedBytes = Object.getOwnPropertyDescriptor(typed, "byteLength").get;
const inputTypes = new Map([...arrays.values()].map(Type => [Type.name, Type]));
const privateByteLength = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength").get;
