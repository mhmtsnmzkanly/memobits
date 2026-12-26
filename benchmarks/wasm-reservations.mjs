// Instrument the reservation helper in a separate Core Wasm instance.
function leb(n) {
  const out = [];
  do { let b = n & 127; n >>>= 7; if (n) b |= 128; out.push(b); } while (n);
  return Buffer.from(out);
}
function str(s) { const b = Buffer.from(s); return Buffer.concat([leb(b.length), b]); }
function reader(b) {
  let p = 0;
  return { get pos() { return p; }, byte() { return b[p++]; },
    num() { let n = 0, shift = 0, v; do { v = b[p++]; n += (v & 127) * 2 ** shift; shift += 7; } while (v & 128); return n; },
    take(n) { const x = b.subarray(p, p+n); p += n; return x; },
    string() { return this.take(this.num()).toString(); } };
}
export function instrument(wasm, counters) {
  const r = reader(wasm); const header = r.take(8); const sections = [];
  while (r.pos < wasm.length) { const id = r.byte(), size = r.num(); sections.push([id, r.take(size)]); }
  const get = id => sections.find(s => s[0] === id);
  if (get(2)) throw Error('Benchmark requires a guest without imports');
  const mem = get(5); if (!mem) throw Error('Missing memory');
  const globals = get(6), gr = globals && reader(globals[1]);
  const globalCount = gr ? gr.num() : 0;
  const ex = get(7), er = reader(ex[1]), exportCount = er.num();
  let exp = er.take(ex[1].length - er.pos);
  const extra = [str('__bench_memory'), Buffer.from([2, 0])];
  if (counters) {
    extra.push(str('__bench_calls'), Buffer.from([3]), leb(globalCount),
      str('__bench_bytes'), Buffer.from([3]), leb(globalCount+1));
    const suffix = Buffer.from([0x7f, 1, 0x41, 0, 0x0b, 0x7f, 1, 0x41, 0, 0x0b]);
    if (!globals) throw Error('Missing globals');
    globals[1] = Buffer.concat([leb(globalCount+2), globals[1].subarray(gr.pos), suffix]);
    const tr = reader(get(1)[1]); const types = [];
    for (let n = tr.num(); n--; ) {
      if (tr.byte() !== 0x60) throw Error('Unsupported type');
      const args = Array.from(tr.take(tr.num())), results = Array.from(tr.take(tr.num()));
      types.push([args, results]);
    }
    const fr = reader(get(3)[1]); const funcs = Array.from({length:fr.num()}, () => fr.num());
    const signature = i => types[funcs[i]].map(a => a.join(',')).join('->');
    // Emitter places copy, release and reservation helpers consecutively.
    const copy = funcs.findIndex((_, i) => signature(i) === '127,127,127,127,127->127' &&
      i+2 < funcs.length && signature(i+1) === '127->' && signature(i+2) === '127->127');
    if (copy < 0) throw Error('Cannot identify allocator reservation helper');
    const code = get(10), cr = reader(code[1]), count = cr.num(), bodies = [];
    for (let i=0; i<count; i++) {
      let body = cr.take(cr.num());
      if (i === copy+2) {
        const br = reader(body);
        for (let n=br.num(); n--; ) { br.num(); br.byte(); }
        const prefix = body.subarray(0,br.pos);
        // Increment calls and requested bytes (local 0 is request size).
        const inc = Buffer.concat([
          Buffer.from([0x23]), leb(globalCount), Buffer.from([0x41,1,0x6a,0x24]), leb(globalCount),
          Buffer.from([0x23]), leb(globalCount+1), Buffer.from([0x20,0,0x6a,0x24]), leb(globalCount+1)
        ]);
        body = Buffer.concat([prefix, inc, body.subarray(br.pos)]);
      }
      bodies.push(leb(body.length), body);
    }
    code[1] = Buffer.concat([leb(count), ...bodies]);
  }
  ex[1] = Buffer.concat([leb(exportCount + (counters ? 3 : 1)), exp, ...extra]);
  return Buffer.concat([header, ...sections.flatMap(([id,b]) => [Buffer.from([id]), leb(b.length), b])]);
}
