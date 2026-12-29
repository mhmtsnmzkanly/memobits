// Trusted shell. Simulation and saved-state validation belong to the guest.
import {openWorkerSession} from './worker-session.mjs';
import {createRenderer, validateFrame} from './render.mjs';
const $ = id => document.getElementById(id);
const notice = message => { $('notice').textContent = message; };
const allowed = new Set(['draw.iso','draw.gl','input','storage','sound']);
const supported = new Set(['jump','place','interact','zoom']);
let config, wasm, session, renderer, words, pendingDraw = false;
let paused = false, busy = false, closed = false, failed = false;
let last = 0, accumulator = 0, nextStats = 0, edge = 0, lastSent = 0;
const lifetime = new AbortController();
let audio, raf, soundEnabled = false, latency = 0, transferred = 0;
let operations = [], keys = new Map(), pointers = new Map();
const directions = new Map([['ArrowLeft',1],['KeyA',1],['ArrowRight',2],['KeyD',2],
  ['ArrowUp',4],['KeyW',4],['ArrowDown',8],['KeyS',8]]);
const actions = new Map([['KeyE',16],['Space',32],['KeyB',64],['KeyR',128],
  ['Enter',256],['Equal',512],['NumpadAdd',512],['Minus',1024],['NumpadSubtract',1024]]);
const granted = name => config?.grants.includes(name);
const control = name => !config?.controls || config.controls.includes(name);
function inputClear() { keys.clear(); pointers.clear(); edge = 0; }
function inputBit(bit) {
  if (!granted('input') || failed || closed) return;
  if (bit === 128 || bit === 256) { paused = false; last = 0; }
  if (!paused) edge |= bit;
}
function held() {
  let value = 0;
  for (const bit of keys.values()) value |= bit;
  for (const bit of pointers.values()) value |= bit;
  return value;
}
function pause(value) {
  paused = value; last = 0; accumulator = 0; inputClear(); refreshControls();
}
function refreshControls() {
  const stage = words?.[1];
  $('primary').disabled = failed ? false : !words || !granted('input') || (stage === 1 && !paused);
  $('primary').textContent = failed ? 'Reload playhouse' : paused ? 'Resume →' :
    stage === 0 ? 'Start game →' : stage === 1 ? 'Playing' : 'Play again →';
  $('pause').disabled = failed || stage !== 1;
  $('pause').textContent = paused ? 'Resume' : 'Pause';
  $('restart').disabled = failed || !words || !granted('input');
  $('save').disabled = failed || !words || !granted('storage');
  $('load').disabled = failed || !words || !granted('storage');
  $('zoom-in').disabled = failed || !words || !granted('input') || words[8] >= 140 || paused || !control('zoom');
  $('zoom-out').disabled = failed || !words || !granted('input') || words[8] <= 80 || paused || !control('zoom');
  $('scene-label').textContent = failed ? 'Scene unavailable' : paused ? 'Paused' :
    ['Ready to explore','In play','Completed','Run ended'][stage] || 'Loading';
}
function closeAudio() {
  soundEnabled = false;
  if (audio && audio.state !== 'closed') void audio.close().catch(() => {});
}
function showError(error) {
  if (closed || failed) return;
  failed = true; lifetime.abort(); closeAudio(); inputClear(); session?.terminate(); renderer?.close();
  $('scene-status').hidden = false;
  $('scene-status').textContent = 'Scene stopped. Reload to try again.';
  notice(String(error?.message || error)); refreshControls();
}
async function readFile(name, limit) {
  const response = await fetch(new URL(name, import.meta.url), {redirect:'error', credentials:'same-origin'});
  if (!response.ok || Number(response.headers.get('content-length') || 0) > limit) throw Error('Cannot open ' + name);
  const reader = response.body.getReader(), chunks = []; let length = 0;
  try {
    for (;;) {
      const part = await reader.read(); if (part.done) break;
      length += part.value.length;
      if (length > limit) throw Error(name + ' exceeds the size limit');
      chunks.push(part.value);
    }
  } finally { await reader.cancel().catch(() => {}); }
  return new Blob(chunks);
}
function validate(c) {
  const fields = ['version','id','title','description','objective','action','seed','renderer','grants'];
  if (!c || Object.keys(c).some(k => !fields.includes(k) && !['controls','ground'].includes(k)) ||
      fields.some(k => !(k in c)) || c.version !== 1 || typeof c.id !== 'string' ||
      !/^[a-z][a-z0-9-]{0,63}$/.test(c.id) ||
      !['title','description','objective','action'].every(k => typeof c[k] === 'string' && c[k].trim() && c[k].length <= 512) ||
      !Number.isInteger(c.seed) || c.seed < 0 || c.seed > 0xffffffff ||
      !['iso','gl'].includes(c.renderer) || !Array.isArray(c.grants) ||
      c.grants.some(g => !allowed.has(g)) || new Set(c.grants).size !== c.grants.length ||
      !c.grants.includes('draw.' + c.renderer) || c.grants.includes('draw.' + (c.renderer === 'iso' ? 'gl' : 'iso')) ||
      ('ground' in c && (!['grass','island'].includes(c.ground) || (c.ground === 'island' && c.renderer !== 'gl'))) ||
      ('controls' in c && (!Array.isArray(c.controls) || c.controls.some(v => !supported.has(v)) ||
        new Set(c.controls).size !== c.controls.length)))
    throw Error('Invalid game configuration');
  return c;
}
function acceptFrame(frame) {
  validateFrame(frame);
  transferred += frame.byteLength;
  let changed = !words || words.length !== frame.length;
  if (!changed) for (let i = 0; i < frame.length; i++) if (frame[i] !== words[i]) { changed = true; break; }
  if (changed) { words = frame; pendingDraw = true; }
  $('score').textContent = frame[3] + ' / ' + frame[4];
  $('time').textContent = Math.ceil(frame[5] / 60) + ' s';
  $('carried').textContent = String(frame[6]);
  $('zoom-label').textContent = frame[8] + '%';
  Object.assign(document.body.dataset, {stage:frame[1], tick:frame[2], score:frame[3],
    carried:frame[6], items:frame[15], zoom:frame[8], transferred, latency});
  refreshControls();
}
function soundEffect(id) {
  if (!id || !soundEnabled || !audio || audio.state !== 'running') return;
  try {
    const osc = audio.createOscillator(), gain = audio.createGain(), t = audio.currentTime;
    osc.type = 'sine'; osc.frequency.setValueAtTime(330 + (id % 7) * 55, t);
    osc.frequency.exponentialRampToValueAtTime(550 + (id % 5) * 60, t + .09);
    gain.gain.setValueAtTime(.0001,t); gain.gain.exponentialRampToValueAtTime(.055,t+.012);
    gain.gain.exponentialRampToValueAtTime(.0001,t+.13);
    osc.connect(gain); gain.connect(audio.destination); osc.start(t); osc.stop(t+.14);
    osc.onended = () => { osc.disconnect(); gain.disconnect(); };
  } catch { notice('Sound unavailable in this browser.'); }
}
const saveKey = () => 'memobits-playhouse:v1:' + config.id;
function enqueue(op) {
  if (failed || closed || !session) return;
  if (operations.length >= 4) { notice('Action dropped. Please try again.'); return; }
  operations.push(op);
}
async function operation(op) {
  if (op === 'save' && granted('storage')) {
    const value = await session.query('save');
    if (!(value instanceof Uint32Array) || value.byteLength > 65536) throw Error('Save exceeds 64 KiB');
    localStorage.setItem(saveKey(), JSON.stringify(Array.from(value)));
    document.body.dataset.saveBytes = value.byteLength;
    notice('Saved on this browser.');
  } else if (op === 'load' && granted('storage')) {
    const raw = localStorage.getItem(saveKey());
    if (!raw) { notice('No saved game on this browser.'); return; }
    if (raw.length > 800000) throw Error('Saved game exceeds the limit');
    const list = JSON.parse(raw);
    if (!Array.isArray(list) || list.length * 4 > 65536 ||
        list.some(n => !Number.isInteger(n) || n < 0 || n > 0xffffffff)) throw Error('Invalid saved game');
    const candidate = await openWorkerSession(wasm, {dispose:'dispose', maxBytes:65536, signal:lifetime.signal});
    try {
      await candidate.load('load', Uint32Array.from(list));
      if (await candidate.query('load_ok') !== 1) { notice('Saved game was rejected. Current game kept.'); return; }
      const frame = await candidate.query('frame');
      validateFrame(frame);
      lifetime.signal.throwIfAborted();
      acceptFrame(frame);
      const old = session; session = candidate;
      await old.close().catch(() => old.terminate());
      lifetime.signal.throwIfAborted();
      paused = false; last = 0; lastSent = 0; accumulator = 0; inputClear(); refreshControls();
      notice('Saved game reopened.');
    } finally { if (session !== candidate) await candidate.close().catch(() => candidate.terminate()); }
  }
}
async function pump(now) {
  if (busy || failed || closed || !session) return;
  busy = true;
  try {
    if (operations.length) {
      const op = operations.shift();
      try { await operation(op); } catch (e) { if (!lifetime.signal.aborted) notice('Could not ' + op + ': ' + e.message); }
      last = 0; accumulator = 0;
      return;
    }
    if (paused || document.hidden) { last = 0; accumulator = 0; return; }
    if (!last) last = now;
    accumulator = Math.min(4, accumulator + Math.max(0, now - last) * 60 / 1000);
    last = now;
    const stage = words?.[1];
    let frames = Math.floor(accumulator + 1e-6);
    let bits = granted('input') ? held() | edge : 0;
    // Release a pulse before sending it again, even on the ready screen.
    const blocked = bits & lastSent & ~15;
    bits &= ~blocked;
    if (stage !== 1) { frames = (edge || lastSent) ? 1 : 0; accumulator = 0; }
    else if (frames < 2 && !edge) return;
    if (!frames && edge) frames = 1;
    if (!frames) return;
    accumulator = Math.max(0, accumulator - frames); edge &= blocked; lastSent = bits;
    const started = performance.now();
    const effect = await session.update('update', bits, frames);
    const frame = await session.query('frame');
    latency = performance.now() - started;
    acceptFrame(frame); soundEffect(effect);
    if (now >= nextStats) {
      const s = await session.stats(); nextStats = now + 1000;
      Object.assign(document.body.dataset, {pages:s.pages, bytesRead:s.bytesRead, bytesWritten:s.bytesWritten});
    }
  } catch (error) { showError(error); }
  finally { busy = false; }
}
function loop(now) {
  if (closed || failed) return;
  if (pendingDraw && renderer && words) {
    try {
      renderer.draw(words, now / 1000); pendingDraw = false;
      const stats = renderer.stats();
      Object.assign(document.body.dataset, {draws:stats.draws, calls:stats.calls, handles:stats.handles});
      $('scene-status').hidden = true;
    } catch (error) { showError(error); return; }
  }
  void pump(now); raf = requestAnimationFrame(loop);
}
function bindInput() {
  const enabledAction = bit => bit === 16 ? control('interact') : bit === 32 ? control('jump') :
    bit === 64 ? control('place') : bit === 512 || bit === 1024 ? control('zoom') : true;
  window.addEventListener('keydown', e => {
    if ($('settings-dialog').open || /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName) ||
        (e.target.tagName === 'BUTTON' && ['Enter','Space'].includes(e.code)) || !granted('input')) return;
    const bit = directions.get(e.code) || actions.get(e.code);
    if (!bit || !enabledAction(bit)) return;
    e.preventDefault();
    if (e.repeat) return;
    if (directions.has(e.code)) {
      if (!paused) { keys.set(e.code, bit); edge |= bit; }
    } else inputBit(bit);
  });
  window.addEventListener('keyup', e => keys.delete(e.code));
  window.addEventListener('blur', inputClear);
  document.addEventListener('click', e => {
    if (e.detail > 0 && e.target.closest('button:not([data-bit])')) e.target.closest('button').blur();
  });
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) { pause(true); notice('Paused while this tab is hidden.'); }
  });
  for (const button of document.querySelectorAll('[data-bit]')) {
    const bit = Number(button.dataset.bit);
    if (!enabledAction(bit) || !granted('input')) { button.hidden = true; continue; }
    button.addEventListener('pointerdown', e => {
      e.preventDefault(); button.setPointerCapture(e.pointerId);
      if (paused) return;
      if (bit < 16) { pointers.set(e.pointerId, bit); edge |= bit; }
      else inputBit(bit);
    });
    const release = e => pointers.delete(e.pointerId);
    button.addEventListener('pointerup', release);
    button.addEventListener('pointercancel', release);
    button.addEventListener('lostpointercapture', release);
    // Keyboard activation of a touch control remains available.
    button.addEventListener('click', e => { if (e.detail === 0) inputBit(bit); });
  }
  $('primary').onclick = () => {
    if (failed) { location.reload(); return; }
    if (paused) { pause(false); return; }
    inputBit(words?.[1] === 0 ? 256 : 128);
  };
  $('restart').onclick = () => inputBit(128);
  $('pause').onclick = () => pause(!paused);
  $('zoom-in').onclick = () => inputBit(512);
  $('zoom-out').onclick = () => inputBit(1024);
  $('save').onclick = () => enqueue('save');
  $('load').onclick = () => enqueue('load');
  let resumeSettings = false;
  $('settings').onclick = () => {
    resumeSettings = !paused && words?.[1] === 1;
    if (resumeSettings) pause(true);
    $('settings-dialog').showModal();
  };
  $('settings-dialog').addEventListener('close', () => { if (resumeSettings && !document.hidden) pause(false); });
  $('sound').onchange = async () => {
    soundEnabled = false;
    if (!$('sound').checked) return;
    try {
      audio ??= new AudioContext();
      await audio.resume();
      if (lifetime.signal.aborted) { closeAudio(); return; }
      soundEnabled = true; soundEffect(1);
    } catch { $('sound').checked = false; notice('Sound unavailable in this browser.'); }
  };
}
async function boot() {
  try {
    config = validate(JSON.parse(await (await readFile('game.json', 16384)).text()));
    document.title = config.title + ' · Memobits Playhouse';
    $('title').textContent = config.title;
    $('description').textContent = config.description;
    $('objective').textContent = config.objective;
    $('action-label').textContent = 'Interact';
    $('action-tip').textContent = config.action;
    for (const [name, id] of [['interact','touch-action'],['jump','touch-jump'],['place','touch-place']])
      $(id).hidden = !control(name);
    $('special-hint').textContent = [control('jump') ? 'Space · Jump' : '', control('place') ? 'B · Place' : ''].filter(Boolean).join(' · ');
    $('action-label').parentElement.hidden = !control('interact');
    $('sound').disabled = !granted('sound');
    if (!granted('sound')) $('sound-note').textContent = 'Sound is not granted for this game.';
    $('zoom-in').parentElement.hidden = !control('zoom');
    bindInput(); refreshControls();
    wasm = await (await readFile('state.wasm', 32 * 1024 * 1024)).arrayBuffer();
    session = await openWorkerSession(wasm, {dispose:'dispose', maxBytes:65536, signal:lifetime.signal});
    lifetime.signal.throwIfAborted();
    await session.start('start', config.seed);
    acceptFrame(await session.query('frame'));
    renderer = await createRenderer($('view'), config);
    if (lifetime.signal.aborted) { renderer.close(); session.terminate(); return; }
    $('view').addEventListener('webglcontextlost', () => showError(Error('Graphics context lost. Reload to restore the scene.')));
    raf = requestAnimationFrame(loop);
  } catch (error) { showError(error); }
}
window.addEventListener('pagehide', () => {
  closed = true; lifetime.abort(); cancelAnimationFrame(raf); inputClear();
  session?.terminate(); renderer?.close(); closeAudio();
});
window.addEventListener('pageshow', e => { if (e.persisted && closed) location.reload(); });
$('primary').onclick = () => { if (failed) location.reload(); };
void boot();
