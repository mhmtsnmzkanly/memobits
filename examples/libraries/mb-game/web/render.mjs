// Trusted presentation for version 1 game frames. No simulation runs here.
const W = 960, H = 600, MAX = 256;
const assetURL = name => new URL('./assets/' + name, import.meta.url);
async function bytes(name, limit) {
  const r = await fetch(assetURL(name), {redirect: 'error', credentials: 'same-origin'});
  if (!r.ok || Number(r.headers.get('content-length') || 0) > limit) throw Error('Asset unavailable: ' + name);
  const reader = r.body.getReader(), chunks = [];
  let size = 0;
  try {
    for (;;) {
      const {done, value} = await reader.read();
      if (done) break;
      size += value.length;
      if (size > limit) throw Error('Asset exceeds limit: ' + name);
      chunks.push(value);
    }
  } finally { await reader.cancel().catch(() => {}); }
  return new Blob(chunks);
}
async function bitmap(name, limit, width, height) {
  const b = await createImageBitmap(await bytes(name, limit));
  if (b.width !== width || b.height !== height) { b.close(); throw Error('Invalid image dimensions'); }
  return b;
}
export function validateFrame(w) {
  if (!(w instanceof Uint32Array) || w.length < 16 || w[0] !== 1 ||
      w[1] > 3 || w[15] > MAX || w.length !== 16 + w[15]*10 || w[8] < 80 || w[8] > 140)
    throw Error('Invalid frame packet');
  for (let i = 16; i < w.length; i += 10) {
    if (w[i] < 1 || w[i] > 20 || !w[i+4] || !w[i+5] || !w[i+6] ||
        w[i+4] > 100000 || w[i+5] > 100000 || w[i+6] > 100000)
      throw Error('Invalid frame object');
  }
}
function iso(ctx, atlas) {
  let draws = 0, calls = 0, closed = false;
  // Crop each authored sprite to its actual coverage before scaling it to
  // the projected bounds of the instance.
  const scratch = typeof OffscreenCanvas === 'function'
    ? new OffscreenCanvas(960,768) : document.createElement('canvas');
  scratch.width=960; scratch.height=768;
  const pixels = scratch.getContext('2d',{willReadFrequently:true});
  pixels.drawImage(atlas,0,0);
  const rgba = pixels.getImageData(0,0,960,768).data;
  const crops = [];
  for(let id=0;id<20;id++) {
    const tx=id%5*192, ty=Math.floor(id/5)*192;
    let l=192,t=192,r=-1,b=-1;
    for(let y=0;y<192;y++) for(let x=0;x<192;x++) {
      if(rgba[((ty+y)*960+tx+x)*4+3]) {
        l=Math.min(l,x); t=Math.min(t,y); r=Math.max(r,x); b=Math.max(b,y);
      }
    }
    if(r<l) throw Error('Empty atlas sprite');
    crops.push([tx+l,ty+t,r-l+1,b-t+1]);
  }
  function diamond(x,y,rx,ry,color) {
    ctx.fillStyle = color; ctx.beginPath(); ctx.moveTo(x,y-ry);
    ctx.lineTo(x+rx,y); ctx.lineTo(x,y+ry); ctx.lineTo(x-rx,y); ctx.closePath(); ctx.fill(); calls++;
  }
  return {
    draw(w, seconds = 0) {
      if (closed) throw Error('Renderer closed');
      validateFrame(w);
      const scale = 40*w[8]/100, cx=(w[9]|0)/1000, cy=(w[10]|0)/1000, cz=(w[11]|0)/1000;
      const sky = ctx.createLinearGradient(0,0,0,H);
      sky.addColorStop(0,'#a9d5cb'); sky.addColorStop(.48,'#dce4bc'); sky.addColorStop(1,'#97bb84');
      ctx.fillStyle=sky; ctx.fillRect(0,0,W,H);
      // Ground diamonds are a view-space decoration anchored to the world.
      const gx = Math.floor(cx), gz = Math.floor(cz);
      const radius = Math.ceil((W + H*2)/(scale*2))+4;
      for (let x=gx-radius;x<=gx+radius;x++) for (let z=gz-radius;z<=gz+radius;z++) {
        const sx=W/2+((x-cx)-(z-cz))*scale;
        const sy=H/2+((x-cx)+(z-cz))*scale/2+cy*scale;
        if (sx < -scale || sx > W+scale || sy < -scale || sy > H+scale) continue;
        const hash = ((Math.imul(x,73856093)^Math.imul(z,19349663)) >>> 0);
        diamond(sx,sy,scale,scale/2,['#bad29b','#bed69e','#b8d098','#c1d69e'][hash%4]);
        if (hash%13===0) {
          ctx.fillStyle='#9abb82'; ctx.fillRect(sx-3,sy,2,2); ctx.fillRect(sx+1,sy-2,2,2);
        }
      }
      // Flat terrain decals must stay beneath raised sprites even when their
      // centers sort closer to the camera. Preserve guest order within layers.
      for (let layer=0;layer<2;layer++) for (let i=16;i<w.length;i+=10) {
        const id=w[i], x=w[i+8]|0, y=w[i+9]|0;
        const terrain = [11,14,16,17].includes(id);
        if ((layer === 0) !== terrain) continue;
        const hx=w[i+4]/1000, hy=w[i+5]/1000, hz=w[i+6]/1000;
        const worldY=(w[i+2]|0)/1000;
        if (x < -300 || x > W+300 || y < -300 || y > H+300) continue;
        const groundY=y+worldY*scale;
        if (![11,14,16,17,7].includes(id)) {
          ctx.fillStyle='rgba(57,75,49,.20)'; ctx.beginPath();
          ctx.ellipse(x+scale*.12,groundY,Math.max(3,(hx+hz)*scale*.72),Math.max(2,(hx+hz)*scale*.28),0,0,Math.PI*2); ctx.fill(); calls++;
        }
        const width=(hx+hz)*scale*2, height=(hy+(hx+hz)/2)*scale*2;
        const bob=(id===1 || id===2) ? Math.sin((w[i+7]%4)*Math.PI/2)*scale*.035 : 0;
        ctx.drawImage(atlas,...crops[id-1],x-width/2,y-height/2-bob,width,height); calls++;
      }
      draws++;
    },
    close() { if (!closed) {closed=true; atlas.close();} },
    stats() { return {draws, calls, handles: closed ? 0 : 1, closed, lost:false}; }
  };
}
const skyVS = `#version 300 es
precision highp float;
out vec2 uv;
void main() {
  vec2 p=vec2(float((gl_VertexID<<1)&2),float(gl_VertexID&2));
  uv=p; gl_Position=vec4(p*2.-1.,0.,1.);
}`;
const skyFS = `#version 300 es
precision highp float;
in vec2 uv; out vec4 color;
void main() {
  vec3 low=vec3(.86,.89,.73), high=vec3(.55,.78,.78);
  color=vec4(mix(low,high,clamp(uv.y,0.,1.)),1.);
}`;
const meshVS = `#version 300 es
precision highp float;
layout(location=0) in vec3 pos;
layout(location=1) in vec3 normal;
layout(location=2) in vec2 tex;
layout(location=3) in vec4 origin;
layout(location=4) in vec4 size;
uniform mat4 vp;
out vec3 n; out vec3 world; out vec2 uv;
void main() {
  float c=cos(origin.w), s=sin(origin.w);
  mat3 rot=mat3(c,0.,-s, 0.,1.,0., s,0.,c);
  world=origin.xyz+rot*(pos*size.xyz);
  n=normalize(rot*(normal/size.xyz));
  uv=tex; gl_Position=vp*vec4(world,1.);
}`;
const meshFS = `#version 300 es
precision highp float;
in vec3 n; in vec3 world; in vec2 uv;
uniform sampler2D palette; uniform vec3 eye;
out vec4 color;
void main() {
  vec3 base=texture(palette,uv).rgb;
  float light=max(dot(normalize(n),normalize(vec3(-.7,1.6,1.1))),0.);
  vec3 lit=base*(.67+.36*light)+vec3(.025,.022,.012)*light;
  float fog=smoothstep(25.,70.,distance(world,eye))*.7;
  color=vec4(mix(lit,vec3(.86,.89,.73),fog),1.);
}`;
const groundVS = `#version 300 es
precision highp float;
layout(location=0) in vec2 pos;
uniform mat4 vp; uniform vec3 center; uniform bool island;
out vec3 world;
void main() {
  world=vec3(pos.x+center.x,island?-.24:-.015,pos.y+center.z);
  gl_Position=vp*vec4(world,1.);
}`;
const groundFS = `#version 300 es
precision highp float;
in vec3 world; uniform vec3 eye; uniform bool island; out vec4 color;
void main() {
  vec2 p=world.xz;
  float check=mod(floor(p.x)+floor(p.y),2.);
  float wave=sin(p.x*1.7)*cos(p.y*1.3)*.008;
  vec3 grass=mix(vec3(.64,.76,.53),vec3(.67,.78,.55),check)+wave;
  // Authored tile meshes form the island above this surrounding water.
  if (island) {
    float ripples=sin(p.y*5.+sin(p.x*1.7))*sin(p.x*1.2+p.y*.4);
    float glint=smoothstep(.78,.98,ripples)*.12;
    grass=mix(vec3(.30,.64,.67),vec3(.37,.70,.71),.5+.5*sin(p.x*.7+p.y*.9))+glint;
  }
  float fog=smoothstep(23.,65.,distance(world,eye));
  color=vec4(mix(grass,island?vec3(.70,.84,.80):vec3(.86,.89,.73),fog),1.);
}`;
const shadowVS = `#version 300 es
precision highp float;
layout(location=0) in vec2 pos;
layout(location=3) in vec4 origin;
layout(location=4) in vec4 size;
uniform mat4 vp;
out vec2 q;
void main() {
  q=pos;
  gl_Position=vp*vec4(origin.x+pos.x*size.x,origin.y,origin.z+pos.y*size.z,1.);
}`;
const shadowFS = `#version 300 es
precision highp float;
in vec2 q; out vec4 color;
void main() {
  float a=(1.-smoothstep(.65,1.,length(q)))*.24;
  color=vec4(.18,.24,.13,a);
}`;
const sub=(a,b)=>a.map((v,i)=>v-b[i]);
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const norm=a=>{const l=Math.hypot(...a); return a.map(v=>v/l);};
function viewProjection(eye, target) {
  const z=norm(sub(eye,target)), x=norm(cross([0,1,0],z)), y=cross(z,x);
  const v=[x[0],y[0],z[0],0,x[1],y[1],z[1],0,x[2],y[2],z[2],0,-dot(x,eye),-dot(y,eye),-dot(z,eye),1];
  const f=1/Math.tan(Math.PI/7), aspect=W/H, near=.1, far=100;
  const p=[f/aspect,0,0,0,0,f,0,0,0,0,(far+near)/(near-far),-1,0,0,2*far*near/(near-far),0];
  const out=new Float32Array(16);
  for(let c=0;c<4;c++) for(let r=0;r<4;r++)
    for(let k=0;k<4;k++) out[c*4+r]+=p[k*4+r]*v[c*4+k];
  return out;
}
function validateModels(data) {
  if (!data || data.version!==1 || !Array.isArray(data.models) || data.models.length!==20) throw Error('Invalid model pack');
  for (let j=0;j<20;j++) {
    const m=data.models[j], v=m.vertices, ix=m.indices;
    if(m.id!==j+1 || !Array.isArray(v) || !v.length || v.length%8 || v.length/8>65535 ||
       !Array.isArray(ix) || !ix.length || ix.length%3 || ix.length>393210) throw Error('Invalid mesh');
    for(let i=0;i<v.length;i++) {
      const a=v[i], k=i%8;
      if (!Number.isFinite(a) || (k<3 && Math.abs(a)>1.001) ||
          (k>=3 && k<6 && Math.abs(a)>1.001) || (k>=6 && (a<0 || a>1))) throw Error('Invalid vertex');
    }
    for(const i of ix) if(!Number.isInteger(i) || i<0 || i>=v.length/8) throw Error('Invalid index');
    for(let i=0;i<ix.length;i+=3) {
      const a=ix[i]*8,b=ix[i+1]*8,c=ix[i+2]*8;
      const ab=[0,1,2].map(k=>v[b+k]-v[a+k]), ac=[0,1,2].map(k=>v[c+k]-v[a+k]);
      if(dot(cross(ab,ac),v.slice(a+3,a+6))<=0) throw Error('Invalid mesh winding');
    }
  }
  return data.models;
}
function glRenderer(canvas, models, palette, config) {
  const gl=canvas.getContext('webgl2',{alpha:false,antialias:true});
  if(!gl) throw Error('WebGL 2 is unavailable');
  let resources=[], draws=0, closed=false, lost=false, batches=0, calls=0;
  const track=(obj,del)=>{if(!obj) throw Error('WebGL allocation failed'); resources.push(()=>del.call(gl,obj)); return obj;};
  const buffer=()=>track(gl.createBuffer(),gl.deleteBuffer);
  const vao=()=>track(gl.createVertexArray(),gl.deleteVertexArray);
  function program(vs,fs) {
    const shaders=[];
    try {
      for(const [type,src] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]) {
        const s=gl.createShader(type);
        if(!s) throw Error('Shader allocation failed');
        shaders.push(s); gl.shaderSource(s,src); gl.compileShader(s);
        if(!gl.getShaderParameter(s,gl.COMPILE_STATUS)) throw Error('Shader compilation failed: '+gl.getShaderInfoLog(s));
      }
      const p=track(gl.createProgram(),gl.deleteProgram);
      for(const s of shaders) gl.attachShader(p,s);
      gl.linkProgram(p);
      if(!gl.getProgramParameter(p,gl.LINK_STATUS)) throw Error('Shader link failed: '+gl.getProgramInfoLog(p));
      return p;
    } finally { for(const s of shaders) gl.deleteShader(s); }
  }
  function attr(loc,n,stride,offset,div=0) {
    gl.enableVertexAttribArray(loc); gl.vertexAttribPointer(loc,n,gl.FLOAT,false,stride,offset);
    gl.vertexAttribDivisor(loc,div);
  }
  function setup() {
    const sky=program(skyVS,skyFS), mesh=program(meshVS,meshFS);
    const ground=program(groundVS,groundFS), shadow=program(shadowVS,shadowFS);
    const empty=vao(), inst=buffer();
    gl.bindBuffer(gl.ARRAY_BUFFER,inst); gl.bufferData(gl.ARRAY_BUFFER,MAX*32,gl.DYNAMIC_DRAW);
    function instanceAttrs() {
      gl.bindBuffer(gl.ARRAY_BUFFER,inst); attr(3,4,32,0,1); attr(4,4,32,16,1);
    }
    const meshes=models.map(m=>{
      const a=vao(); gl.bindVertexArray(a);
      const vb=buffer(); gl.bindBuffer(gl.ARRAY_BUFFER,vb);
      gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(m.vertices),gl.STATIC_DRAW);
      attr(0,3,32,0); attr(1,3,32,12); attr(2,2,32,24);
      const ib=buffer(); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,ib);
      gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(m.indices),gl.STATIC_DRAW);
      instanceAttrs(); return {a,count:m.indices.length};
    });
    const ga=vao(); gl.bindVertexArray(ga);
    const gb=buffer(); gl.bindBuffer(gl.ARRAY_BUFFER,gb);
    gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-80,-80,80,-80,-80,80,-80,80,80,-80,80,80]),gl.STATIC_DRAW);
    attr(0,2,8,0);
    const sa=vao(); gl.bindVertexArray(sa);
    const sb=buffer(); gl.bindBuffer(gl.ARRAY_BUFFER,sb);
    const circle=[];
    for(let i=0;i<32;i++) circle.push(0,0,Math.cos(i*Math.PI/16),Math.sin(i*Math.PI/16),
      Math.cos((i+1)*Math.PI/16),Math.sin((i+1)*Math.PI/16));
    gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(circle),gl.STATIC_DRAW);
    attr(0,2,8,0); instanceAttrs();
    const tex=track(gl.createTexture(),gl.deleteTexture);
    gl.bindTexture(gl.TEXTURE_2D,tex); gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,palette);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
    const loc=(p,n)=>gl.getUniformLocation(p,n);
    return {sky,mesh,ground,shadow,empty,inst,meshes,ga,sa,tex,
      mv:loc(mesh,'vp'),me:loc(mesh,'eye'),mp:loc(mesh,'palette'),
      gv:loc(ground,'vp'),gc:loc(ground,'center'),ge:loc(ground,'eye'),gi:loc(ground,'island'),sv:loc(shadow,'vp')};
  }
  function release() {
    for(const del of resources.reverse()) del();
    resources=[];
  }
  let s;
  try { s=setup(); } catch(e) { release(); throw e; }
  const onLost=e=>{e.preventDefault(); lost=true;};
  // Restart explicitly after loss. The owner can close and create a new renderer.
  canvas.addEventListener('webglcontextlost',onLost);
  const groups=Array.from({length:20},()=>[]), shadows=[];
  function upload(a) {
    gl.bindBuffer(gl.ARRAY_BUFFER,s.inst);
    gl.bufferSubData(gl.ARRAY_BUFFER,0,new Float32Array(a));
  }
  return {
    draw(w, seconds=0) {
      if(closed) throw Error('Renderer closed');
      if(lost || gl.isContextLost()) {lost=true; throw Error('WebGL context lost; recreate renderer');}
      validateFrame(w);
      const player=[(w[12]|0)/1000,(w[13]|0)/1000,(w[14]|0)/1000];
      const zoom=w[8]/100, eye=[player[0],player[1]+5.6/zoom,player[2]+8/zoom];
      const target=[player[0],player[1]+.3,player[2]-1.0], vp=viewProjection(eye,target);
      gl.viewport(0,0,canvas.width,canvas.height);
      gl.disable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE); gl.disable(gl.BLEND);
      gl.useProgram(s.sky); gl.bindVertexArray(s.empty); gl.drawArrays(gl.TRIANGLES,0,3); calls++;
      gl.enable(gl.DEPTH_TEST); gl.depthMask(true); gl.clear(gl.DEPTH_BUFFER_BIT);
      gl.useProgram(s.ground); gl.uniformMatrix4fv(s.gv,false,vp);
      gl.uniform3fv(s.gc,player); gl.uniform3fv(s.ge,eye);
      gl.uniform1i(s.gi,config.ground === 'island' ? 1 : 0);
      gl.bindVertexArray(s.ga); gl.drawArrays(gl.TRIANGLES,0,6); calls++;
      for(const g of groups) g.length=0;
      shadows.length=0;
      for(let i=16;i<w.length;i+=10) {
        const id=w[i], x=(w[i+1]|0)/1000,y=(w[i+2]|0)/1000,z=(w[i+3]|0)/1000;
        const hx=w[i+4]/1000,hy=w[i+5]/1000,hz=w[i+6]/1000;
        const actor=id===1 || id===2;
        const phase=(w[i+7]%4)*Math.PI/2;
        const angle=actor ? Math.sin(phase)*.13 : 0;
        const bob=actor ? Math.abs(Math.sin(phase))*.025 : 0;
        groups[id-1].push(x,y+bob,z,angle,hx,hy,hz,0);
        if(![7,11,14,16,17].includes(id))
          shadows.push(x+.05,Math.max(.005,y-hy+.008),z,0,hx*1.16,1,hz*1.16,0);
      }
      if(shadows.length) {
        gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);
        gl.depthMask(false); gl.useProgram(s.shadow); gl.uniformMatrix4fv(s.sv,false,vp);
        gl.bindVertexArray(s.sa); upload(shadows);
        gl.drawArraysInstanced(gl.TRIANGLES,0,96,shadows.length/8); calls++;
        gl.depthMask(true); gl.disable(gl.BLEND);
      }
      gl.enable(gl.CULL_FACE); gl.cullFace(gl.BACK); gl.frontFace(gl.CCW);
      gl.useProgram(s.mesh); gl.uniformMatrix4fv(s.mv,false,vp); gl.uniform3fv(s.me,eye);
      gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D,s.tex); gl.uniform1i(s.mp,0);
      batches=0;
      for(let j=0;j<20;j++) {
        const g=groups[j]; if(!g.length) continue;
        const m=s.meshes[j]; gl.bindVertexArray(m.a); upload(g);
        gl.drawElementsInstanced(gl.TRIANGLES,m.count,gl.UNSIGNED_SHORT,0,g.length/8); calls++; batches++;
      }
      gl.bindVertexArray(null); draws++;
    },
    close() {
      if(closed) return;
      closed=true; canvas.removeEventListener('webglcontextlost',onLost); gl.useProgram(null); gl.bindVertexArray(null); release(); palette.close();
    },
    stats() { return {draws,calls,batches,handles:closed?0:resources.length,closed,lost:lost || gl.isContextLost()}; }
  };
}
export async function createRenderer(canvas, config) {
  if(!config || !['iso','gl'].includes(config.renderer)) throw Error('Unknown renderer');
  canvas.width=W; canvas.height=H;
  if(config.renderer==='iso') {
    const ctx=canvas.getContext('2d',{alpha:false});
    if(!ctx) throw Error('Canvas 2D unavailable');
    const atlas=await bitmap('atlas.png',256*1024,960,768);
    try { return iso(ctx,atlas); } catch(e) { atlas.close(); throw e; }
  }
  const raw=await bytes('models.json',6*1024*1024);
  const models=validateModels(JSON.parse(await raw.text()));
  const palette=await bitmap('palette.png',4096,256,1);
  try { return glRenderer(canvas,models,palette,config); }
  catch(e) { palette.close(); throw e; }
}
