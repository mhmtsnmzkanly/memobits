import {openListSession} from "./list-session.mjs";
const find = s => document.querySelector(s);
const canvas=find("canvas"), ctx=canvas.getContext("2d"), angle=find("#angle"), zoom=find("#zoom");
const mode=find("select"), spin=find("#spin"), status=find("output");
let session, data, auto=false, previous=0, drag=null, generation=0;
const request=fetch("./regatta.wasm").then(r=>r.arrayBuffer());
function render(){
    if(!session)return;
    const start=performance.now();
    session.step("frame", +angle.value, +zoom.value);
    const end=performance.now();
    session.readInto(new Uint32Array(data.data.buffer),0);
    ctx.putImageData(data,0,0);
    status.value="TURN "+angle.value+" · DIST "+zoom.value+" · "+(end-start).toFixed(1)+" MS CPU · "+session.stats().pages+" PAGES";
}
async function reset(){
    const id=++generation;
    const next=await openListSession(await request);
    if(id!==generation){next.close();return;}
    session?.close();
    session=next;
    const high=+mode.value;
    session.start("start",high);
    canvas.width=high?1280:640;
    canvas.height=high?720:480;
    data=ctx.createImageData(canvas.width,canvas.height);
    render();
}
function animate(value){
    auto=value;
    spin.textContent=auto?"Pause":"Orbit ▶";
}
function manual(){animate(false); render();}
spin.onclick=()=>animate(!auto);
mode.onchange=reset;
angle.oninput=zoom.oninput=manual;
canvas.onpointerdown=e=>{canvas.setPointerCapture(e.pointerId);drag=[e.clientX,+angle.value];animate(false);};
canvas.onlostpointercapture=()=>{drag=null;};
canvas.onpointermove=e=>{
    if(!drag)return;
    angle.value=(drag[1]+Math.round((e.clientX-drag[0])*256/canvas.clientWidth))&255;
    render();
};
canvas.onwheel=e=>{e.preventDefault();zoom.value=+zoom.value+Math.sign(e.deltaY)*8;manual();};
function tick(t){
    if(auto&&t-previous>=40){previous=t;angle.value=(+angle.value+1)&255;render();}
    requestAnimationFrame(tick);
}
addEventListener("pagehide",e=>{if(!e.persisted){generation++;session?.close();}});
try{await reset();requestAnimationFrame(tick);}catch(e){status.value=e.message;}
