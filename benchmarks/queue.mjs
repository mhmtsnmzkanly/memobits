// Run with: node benchmarks/queue.mjs /path/to/mb
// Each sample calls the same instantiated guest. Guest setup and cleanup are
// included. The FIFO oracle runs inside the guest on every operation.
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';

const compiler = resolve(process.argv[2] ?? 'target/debug/mb');
const cases = [
  ...[1, 3, 8, 32, 128, 512, 1024, 4096, 8192].flatMap(size => ['alternating', 'prefilled-ring-proxy', 'full-drain'].map(kind => ({ kind, size }))),
  { kind: 'event-burst', size: 3 },
];
const rounds = 2048;
const root = mkdtempSync(join(tmpdir(), 'memobits-queue-'));
mkdirSync(join(root, 'src'));
try {
  for (const allocator of ['fixed', 'growable']) {
    for (const { kind, size } of cases) {
      writeFileSync(join(root, 'project.toml'), `[package]
name = "queue-benchmark"
[host.cli]
entry = "main::main"
allocator = "${allocator}"
${allocator === 'fixed' ? 'fixed_heap_pages = 8' : ''}
`);
      const source = kind === 'event-burst' ? `type Event { at: u32, account: u32, amount: i32 }
fn main() -> i32 {
    var q: Queue<Event> = Queue::new();
    loop batch in 0u32..${rounds}u32 {
        loop i in 0u32..3u32 { q.enqueue(Event { at: batch, account: i, amount: i as i32 }); }
        loop i in 0u32..3u32 {
            let event := try q.dequeue() else { return -1; };
            if event.at != batch || event.account != i || event.amount != (i as i32) { return -2; }
        }
    }
    42
}
` : kind === 'full-drain' ? `fn main() -> i32 {
    let n: u32 = ${size};
    var q: Queue<u32> = Queue::with_capacity(n);
    loop i in 0u32..n { q.enqueue(i); }
    loop i in 0u32..n {
        let value := try q.dequeue() else { return -1; };
        if value != i { return -2; }
    }
    if !q.dequeue().is_none() { return -3; }
    42
}
` : kind === 'prefilled-ring-proxy' ? `fn main() -> i32 {
    let n: u32 = ${size};
    var slots: List<u32> = List::with_capacity(n);
    loop i in 0u32..n { slots.push(i); }
    var head: u32 = 0;
    loop j in 0u32..${rounds}u32 {
        if slots[head] != j { return -2; }
        slots[head] = n + j;
        head = (head + 1) % n;
    }
    42
}
` : `fn main() -> i32 {
    let n: u32 = ${size};
    var q: Queue<u32> = Queue::with_capacity(n);
    loop i in 0u32..n { q.enqueue(i); }
    loop j in 0u32..${rounds}u32 {
        let value := try q.dequeue() else { return -1; };
        if value != j { return -2; }
        if !q.try_enqueue(n + j).is_none() { return -3; }
    }
    42
}
`;
      writeFileSync(join(root, 'src/main.mb'), source);
      const build = spawnSync(compiler, ['build', '--core', '--strip', '--output', 'queue.wasm'], { cwd: root, encoding: 'utf8' });
      if (build.status !== 0) throw Error(build.stderr || build.stdout || String(build.error));
      const module = new WebAssembly.Module(readFileSync(join(root, 'queue.wasm')));
      const { exports } = new WebAssembly.Instance(module);
      const run = () => {
        const result = exports.main();
        if (result !== 42) throw Error(`FIFO failed: ${result}`);
      };
      const callsPerSample = 10;
      for (let i = 0; i < 10; i++) run();
      const samples = [];
      for (let i = 0; i < 11; i++) {
        const start = performance.now();
        for (let call = 0; call < callsPerSample; call++) run();
        samples.push((performance.now() - start) / callsPerSample);
      }
      samples.sort((a, b) => a - b);
      console.log(JSON.stringify({ allocator, kind, size, rounds: kind === 'full-drain' ? size : rounds, callsPerSample, median_ms: samples[5], min_ms: samples[0], max_ms: samples[10] }));
    }
  }
} finally {
  rmSync(root, { recursive: true, force: true });
}
