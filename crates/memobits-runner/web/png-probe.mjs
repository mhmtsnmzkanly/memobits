import {createHost} from "./host.mjs";

export async function probePng(bytes, descriptor) {
    const output = [];
    const host = await createHost(bytes, descriptor, {
        allow: ["console"],
        writeByte(value) { output.push(value); },
        write() { throw Error("unexpected text output"); },
    });
    try {
        const result = host.call("main");
        const png = new Uint8Array(output);
        const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", png));
        const bitmap = await createImageBitmap(new Blob([png], {type: "image/png"}));
        try {
            return {result, bytes: png.length, width: bitmap.width, height: bitmap.height,
                sha256: Array.from(digest, n => n.toString(16).padStart(2, "0")).join("")};
        } finally { bitmap.close(); }
    } finally { host.close(); }
}
