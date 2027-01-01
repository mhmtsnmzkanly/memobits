const $ = id => document.getElementById(id);
const samples = [
`M m {
  F f(x){ R x*x; }
}

a=1;
s=0;
W a<11 {
  s=s+m.f(a);
  a=a+1;
}
R s;`,
`a=1;
b=1;
W a<7 {
  b=b*a;
  a=a+1;
}
R b;`,
`L a[4];
a[1]=40;
a[2]=2;
R a[1]+a[2];`,
`W 1 {}
R 0;`];
let active, timer, moduleBytes;
function clear() {
    clearTimeout(timer);
    active?.terminate();
    active = moduleBytes = undefined;
    $("save").disabled = true;
    $("run").textContent = "▶　Run";
    $("run").disabled = false;
    for (const id of ["message","state","size","bytes"]) $(id).textContent = "";
    for (const id of ["vm","native","value"]) $(id).textContent = "—";
}
function edit() {
    clear();
    const text = $("source").value;
    $("lines").textContent = text.split("\n").map((_,i)=>i+1).join("\n");
    $("count").textContent = new TextEncoder().encode(text).length + " / 4096 B";
    $("state").textContent = "Edited";
}
function run() {
    clear();
    const text = $("source").value;
    const worker = active = new Worker("./worker.mjs", {type:"module"});
    $("run").textContent = "■　Stop";
    $("state").textContent = "Running";
    function finish(data) {
        if (worker !== active) return;
        clear();
        if (data.status) {
            $("state").textContent = "Stopped";
            $("message").textContent = data.error + (data.offset === undefined ? "" : " · byte " + data.offset);
            return;
        }
        moduleBytes = data.wasm;
        $("save").disabled = false;
        $("state").textContent = "✓ Matched";
        $("message").textContent = "Both engines returned the same integer.";
        for (const id of ["value","native","vm"]) $(id).textContent = data.value;
        $("size").textContent = data.wasm.length + " B";
        $("bytes").textContent = Array.from(data.wasm.slice(0,32), (n,i) =>
            (i && i%8 === 0 ? "\n" : "") + n.toString(16).padStart(2,"0")).join(" ").trim();
    }
    timer = setTimeout(()=>finish({status:-1,error:"Worker deadline exceeded"}),5000);
    worker.onmessage = e => finish(e.data);
    worker.onerror = e => finish({status:-1,error:e.message || "Worker failed"});
    worker.postMessage(text);
}
$("source").oninput = edit;
$("source").onscroll = () => $("lines").scrollTop = $("source").scrollTop;
$("source").onkeydown = e => {
    if ((e.ctrlKey || e.metaKey) && e.key === "Enter") { e.preventDefault(); run(); }
};
$("run").onclick = () => { if (active) { clear(); $("state").textContent = "Cancelled"; } else run(); };
$("save").onclick = () => {
    if (!moduleBytes) return;
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([moduleBytes], {type:"application/wasm"}));
    a.download = "main.wasm"; a.click();
    setTimeout(()=>URL.revokeObjectURL(a.href),1000);
};
$("example").onchange = () => { $("source").value = samples[$("example").selectedIndex]; edit(); run(); };
$("example").onchange();
