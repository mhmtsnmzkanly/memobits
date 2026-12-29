"""Exercise allocation refusal with a one-page guest heap and embedded input."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
mb = sys.argv[1]
with tempfile.TemporaryDirectory() as tmp:
    project = Path(tmp)
    (project / "src").mkdir()
    (project / "project.toml").write_text(f'''[package]
name = "unicode-low-memory"
[host.cli]
entry = "main::main"
allocator = "fixed"
fixed_heap_pages = 1
[dependencies.uc]
type = "source"
path = {json.dumps(str(root), ensure_ascii=False)}
import = []
''', encoding="utf-8")
    (project / "input.txt").write_text("q" + "̣́" * 16000, encoding="utf-8")
    (project / "src/main.mb").write_text('''fn main() -> i32 {
    let text := embed_text("input.txt");
    if uc::try_nfc(text.borrow()).is_some() { return 1; }
    if uc::try_nfd(text.borrow()).is_some() { return 2; }
    if uc::try_nfkc(text.borrow()).is_some() { return 3; }
    if uc::try_nfkd(text.borrow()).is_some() { return 4; }
    if uc::try_uppercase(text.borrow()).is_some() { return 5; }
    let small := try uc::try_nfd("é") else { return 6; };
    if !small.starts_with("é") { return 7; }
    42
}
''', encoding="utf-8")
    result = subprocess.run([mb, "run", "--project", project / "project.toml"],
                            capture_output=True, text=True, check=True)
    if result.stdout.strip() != "Result: i32(42)":
        raise RuntimeError(result.stdout + result.stderr)
    print("One-page allocation refusal and recovery passed")
