"""Compare EqMap and the LRU example's chained table on the same u64 queries."""

from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
MB = Path(sys.argv[1]).resolve()
SOURCE = """use hash;
IMPORTS
fn main() -> i32 {
    NEW_MAP
    loop i in 0..SIZE {
        keys.put(hash::Key64 { id: i as u64 }, i);
    }
    let last := hash::Key64 { id: SIZEu64 - 1u64 };
    let absent := hash::Key64 { id: SIZEu64 };
    var hits: i32 = 0;
    loop i in 0..512 {
        if keys.LOOKUP(last.borrow()) { hits += 1; }
        if keys.LOOKUP(absent.borrow()) { hits += 1; }
    }
    hits
}
"""


def measure(root, size, chained):
    if chained:
        imports = "use hashmap;"
        new = "var keys := hashmap::new_hash_map<hash::Key64, i32>(4u32, hash::key64_eq);"
        lookup = "contains_key"
    else:
        imports = "use containers;\nuse containers::{EqMap, KeyEquality};"
        new = "var keys: EqMap<hash::Key64, i32> = EqMap::new();"
        lookup = "contains"
    source = (SOURCE.replace("IMPORTS", imports).replace("NEW_MAP", new)
              .replace("LOOKUP", lookup).replace("SIZE", str(size)))
    (root / "src/main.mb").write_text(source)
    wasm = root / "map.wasm"
    subprocess.run([MB, "build", "--strip", "--output", wasm], cwd=root,
                   check=True, stdout=subprocess.DEVNULL)
    samples = []
    for _ in range(6):
        start = time.perf_counter()
        result = subprocess.check_output([MB, "run", wasm], cwd=root)
        samples.append(round((time.perf_counter() - start) * 1000, 2))
        if result != b"Result: i32(512)\n":
            raise ValueError(result)
    print(size, lookup, wasm.stat().st_size, samples[1:], statistics.median(samples[1:]))


with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    src = root / "src"
    src.mkdir()
    package = ROOT / "crates/memobits-core/packages/collections"
    shutil.copytree(package / "src", root / "lib/src")
    shutil.copy(package / "project.toml", root / "lib")
    for module in ("hash", "buckets", "hashmap"):
        shutil.copy(ROOT / f"examples/apps/lru-cache/src/{module}.mb", src)
    key = src / "hash.mb"
    key.write_text("""use containers;
use containers::KeyEquality;
""" + key.read_text() + """
pub extend Key64 of KeyEquality {
    type Other = Self;
    fn key_eq(borrow self, other: borrow Key64) -> bool { self.id == other.id }
}
""")
    (root / "project.toml").write_text("""[package]
name='compare'
[host.cli]
entry='main::main'
allocator='fixed'
fixed_heap_pages=1
[dependencies.containers]
type='source'
path='lib'
import=['api::KeyEquality','api::EqMap']
""")
    for n in (5, 8, 64, 256):
        for table in (False, True):
            measure(root, n, table)
