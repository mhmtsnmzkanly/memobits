// Count calls to the production reserve/release helpers in a measurement-only
// copy of a package Core artifact. The input must export the package allocator.
const fs = require('node:fs');
const bytes = fs.readFileSync(process.argv[2]);
let p = 8;
function read(b, pos) {
  let n = 0, shift = 0, x;
  do { x = b[pos.i++]; n += (x & 127) * 2 ** shift; shift += 7; } while (x & 128);
  return n;
}
function leb(n) {
  const a = [];
  do { const x = n & 127; n = Math.floor(n / 128); a.push(x | (n ? 128 : 0)); } while (n);
  return Buffer.from(a);
}
const cat = (...xs) => Buffer.concat(xs.map(x => Buffer.from(x)));
const sections = [];
while (p < bytes.length) {
  const id = bytes[p++], pos = {i:p}, size = read(bytes, pos);
  p = pos.i;
  sections.push({id, data:bytes.subarray(p,p+size)});
  p += size;
}
const original = new WebAssembly.Module(bytes);
if (WebAssembly.Module.imports(original).length) throw Error('Expected import-free package');
const exp = sections.find(s => s.id === 7);
const ep = {i:0}, count = read(exp.data, ep);
const exportStart=ep.i;
let reserve, release;
for (let j=0;j<count;j++) {
  const n=read(exp.data,ep), name=exp.data.subarray(ep.i,ep.i+n).toString();
  ep.i+=n;
  const kind=exp.data[ep.i++], index=read(exp.data,ep);
  if (kind===0 && name==='__memobits_package_reserve_v1') reserve=index;
  if (kind===0 && name==='__memobits_package_release_v1') release=index;
}
if (reserve===undefined || release===undefined) throw Error('Missing allocator exports');
const globals=sections.find(s=>s.id===6), gp={i:0};
const ng=read(globals.data,gp);
globals.data=cat(leb(ng+2),globals.data.subarray(gp.i),[0x7f,1,0x41,0,0x0b,0x7f,1,0x41,0,0x0b]);
function exportGlobal(name,index) {
  const b=Buffer.from(name);
  return cat(leb(b.length),b,[3],leb(index));
}
exp.data=cat(leb(count+2),exp.data.subarray(exportStart),
  exportGlobal('__audit_reserve_calls',ng),exportGlobal('__audit_release_calls',ng+1));
function increment(index) {
  return cat([0x23],leb(index),[0x41,1,0x6a,0x24],leb(index));
}
const code=sections.find(s=>s.id===10), cp={i:0}, functions=read(code.data,cp);
const bodies=[];
for (let j=0;j<functions;j++) {
  const n=read(code.data,cp), body=code.data.subarray(cp.i,cp.i+n);
  cp.i+=n;
  if (j===reserve || j===release) {
    const bp={i:0}, groups=read(body,bp);
    for(let k=0;k<groups;k++) { read(body,bp); bp.i++; }
    const instrumented=cat(body.subarray(0,bp.i),increment(j===reserve?ng:ng+1),body.subarray(bp.i));
    bodies.push(cat(leb(instrumented.length),instrumented));
  } else bodies.push(cat(leb(n),body));
}
code.data=cat(leb(functions),...bodies);
const moduleBytes=cat(bytes.subarray(0,8),...sections.map(s=>cat([s.id],leb(s.data.length),s.data)));
const instance=new WebAssembly.Instance(new WebAssembly.Module(moduleBytes));
const result=instance.exports.run();
console.log(JSON.stringify({result,reserveCalls:instance.exports.__audit_reserve_calls.value,
  releaseCalls:instance.exports.__audit_release_calls.value}));
