// Run with the directory containing the four standalone game sites as argument.
// Each site supplies its own installed SDK and unmodified state.wasm.
import {existsSync, readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';

const base = process.argv[2];
if (!base) throw Error('Usage: node examples/libraries/mb-game/tests/reopen.mjs <sites-directory>');

for (const id of ['game-lab', 'mini-market', 'garden', 'colony']) {
  const project = resolve(base, id);
  const site = existsSync(resolve(project, 'state.wasm')) ? project : resolve(project, 'site');
  const {openStateSession} = await import(pathToFileURL(resolve(site, 'list-session.mjs')));
  const wasm = readFileSync(resolve(site, 'state.wasm'));
  const {seed} = JSON.parse(readFileSync(resolve(site, 'game.json'), 'utf8'));
  const open = () => openStateSession(wasm, {dispose: 'dispose', maxBytes: 65536});
  const live = await open();
  try {
    live.start('start', seed);
    live.update('update', 256, 1);
    const words = live.query('save');
    const frame = live.query('frame');
    const restored = await open();
    try {
      restored.load('load', words);
      assert.equal(restored.query('load_ok'), 1, id + ' valid load');
      assert.deepEqual(restored.query('frame'), frame, id + ' reopened frame');
      for (const action of [2, 0, 4, 17, 32, 2, 0, 128]) {
        assert.equal(restored.update('update', action, 3), live.update('update', action, 3));
        assert.deepEqual(restored.query('frame'), live.query('frame'), id + ' next frame');
        assert.deepEqual(restored.query('save'), live.query('save'), id + ' next save');
      }
    } finally {
      restored.close();
    }

    // Each malformed save goes into a fresh candidate. Check rejection before
    // any further operation on that candidate, then dispose it.
    const liveWords = live.query('save');
    const liveFrame = live.query('frame');
    const edits = [['unsupported version', w => { w[1] = 0xffffffff; }]];
    if (id === 'game-lab' || id === 'mini-market') {
      const head = id === 'game-lab' ? 7 : 12;
      edits.push(['invalid scene asset', w => { w[head + 11 + 12 * 24 + 2] = 999; }]);
      edits.push(['invalid hero height', w => { w[head + 11 + 7] = 700; }]);
    }
    if (id === 'mini-market') {
      edits.push(['legacy version 1', w => { w[1] = 1; }]);
      edits.push(['missing goal role', w => { w[12 + 11 + 12 * 83 + 1] = 5; }]);
    }
    if (id === 'garden') {
      edits.push(['invalid clock', w => { w[10] = 0xffffffff; }]);
      edits.push(['disabled gravity', w => { w[14] = 0; }]);
    }
    if (id === 'colony') {
      // The crew positions follow the fixed grid of buildings.
      const cellCount = 32 * 32;
      edits.push(['invalid crew position', w => { w[12 + cellCount] = cellCount; }]);
      edits.push(['missing depot', w => { w[12 + 528] = 0; }]);
    }
    for (const [label, edit] of edits) {
      const bad = words.slice();
      edit(bad);
      const candidate = await open();
      try {
        candidate.load('load', bad);
        assert.equal(candidate.query('load_ok'), 0, id + ': ' + label);
      } finally {
        candidate.close();
      }
      assert.deepEqual(live.query('save'), liveWords, id + ': live save after ' + label);
      assert.deepEqual(live.query('frame'), liveFrame, id + ': live frame after ' + label);
    }
    console.log(id + ': reopen and ' + edits.length + ' rejection cases passed');
  } finally {
    live.close();
  }
}
