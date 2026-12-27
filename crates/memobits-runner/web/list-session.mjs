// Trusted, standalone Memobits Core libraries only. No raw instance, pointer
// or alias into guest memory crosses this adapter's public boundary.
const arrays = new Map([["u8", Uint8Array], ["u32", Uint32Array], ["f64", Float64Array]]);
const scalars = new Set(["u32", "i32", "f32", "f64"]);
const headerSize = 8, descriptorSize = 12, maxPayload = 256 * 1024 * 1024;

function accepts(type, value) {
    if (!Number.isFinite(value)) return false;
    if (type === "f64") return true;
    if (type === "f32") return Number.isFinite(Math.fround(value));
    if (!Number.isInteger(value)) return false;
    if (type === "i32") return value >= -2147483648 && value <= 2147483647;
    return type === "u32" && value >= 0 && value <= 4294967295;
}

function signatures(module) {
    if (WebAssembly.Module.imports(module).length) throw Error("Expected a standalone library");
    const sections = WebAssembly.Module.customSections(module, "memobits.package.interface");
    if (sections.length !== 1) throw Error("Missing or ambiguous package interface");
    const iface = JSON.parse(new TextDecoder("utf-8", {fatal:true}).decode(sections[0]));
    if (iface.format_version !== 12 || !Array.isArray(iface.exports)) {
        throw Error("Unsupported package interface");
    }
    const result = new Map();
    for (const {alias, signature} of iface.exports) {
        if (typeof alias !== "string" || alias.startsWith("__") || result.has(alias)) {
            throw Error("Invalid library export");
        }
        result.set(alias, signature);
    }
    return result;
}

export async function openListSession(bytes, {maxBytes = maxPayload} = {}) {
    if (!Number.isSafeInteger(maxBytes) || maxBytes < 1 || maxBytes > maxPayload) {
        throw RangeError("Invalid payload limit");
    }
    if (new Uint8Array(new Uint32Array([1]).buffer)[0] !== 1) throw Error("Little endian required");
    const module = await WebAssembly.compile(bytes);
    const types = signatures(module);
    return bind((await WebAssembly.instantiate(module)).exports, types, maxBytes);
}

function bind(w, types, maxBytes) {
    let memory = w.__memobits_package_memory_v1;
    if (!(memory instanceof WebAssembly.Memory) || !(memory.buffer instanceof ArrayBuffer) ||
        w.__memobits_package_release_v1?.length !== 1 || w.__memobits_package_reserve_v1?.length !== 1) {
        throw Error("Missing package memory or allocator");
    }
    let current = null, busy = false, calls = 0, bytesRead = 0, bytesWritten = 0;
    let restoreAllocations = 0, restoreReuses = 0;

    // Capacity is measured in bytes. Even f64 payloads only require 4-byte
    // alignment. Do not retain views across reserve, release or guest calls.
    function allocation(header, bytes) {
        const ptr = header + headerSize;
        if (!header || header % 4 || ptr > memory.buffer.byteLength) throw Error("Invalid allocation");
        const end = ptr + new DataView(memory.buffer).getUint32(header, true);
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
    const scratch = reserve(2 * descriptorSize);
    const input = scratch.ptr, output = input + descriptorSize;
    function readResult(Type, borrowed) {
        const [ptr, length, header] = new Uint32Array(memory.buffer, output, 3);
        const size = length * Type.BYTES_PER_ELEMENT;
        if (size > maxBytes) throw RangeError("List result exceeds payload limit");
        if (!header && !ptr && !length) return {Type, ptr, length, header};
        const block = allocation(header, size);
        if (ptr !== block.ptr) throw Error("Invalid list address");
        distinct(block, scratch);
        if (borrowed) distinct(block, current);
        return {...block, Type, length};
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
            args.some((arg, i) => params[i].access !== "owned" || !accepts(params[i].ty, arg)) ||
            (!init && (last.access !== (borrowed ? "borrow" : "owned") ||
                arrays.get(last.ty?.list) !== current.Type)) ||
            (!Type && !(borrowed && scalars.has(result))) ||
            (destination && destination.Type !== Type) ||
            (kind === "step" && Type !== current.Type) ||
            typeof w[name] !== "function" || w[name].length !== params.length + Number(!!Type)) {
            throw TypeError("Unexpected export signature or argument");
        }
        return execute(() => {
            if (!init) {
                new Uint32Array(memory.buffer, input, 3).set([current.ptr, current.length, current.header]);
                args.push(input);
            }
            if (Type) {
                new Uint32Array(memory.buffer, output, 3).fill(0);
                args.push(output);
            }
            // An owned transition consumes the old allocation on entry. The
            // new owner may have the very same address, or a different one.
            if (!borrowed) current = null;
            calls++;
            const scalar = w[name](...args);
            if (!Type) return result === "u32" ? scalar >>> 0 : scalar;
            const next = readResult(Type, borrowed);
            if (!borrowed) {
                current = next;
                return;
            }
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
        });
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
    function queryInto(destination, name, ...args) {
        const view = checkedView(destination, null);
        const count = invoke("query", name, args, view);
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
    return Object.freeze({
        start: (name, ...args) => invoke("start", name, args),
        step: (name, ...args) => invoke("step", name, args),
        query: (name, ...args) => invoke("query", name, args),
        queryInto, snapshot, readInto, restore, close,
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
