"""Build a temporary conformance guest with the full published test corpus."""
import hashlib
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
ucd = Path(sys.argv[1])
mb = sys.argv[2]
for row in (root / "sources.sha256").read_text().splitlines():
    digest, name = row.split()
    if hashlib.sha256((ucd / name).read_bytes()).hexdigest() != digest:
        raise ValueError(name)


def rows(name):
    for line in (ucd / name).read_text(encoding="utf8").splitlines():
        text = line.partition("#")[0].strip()
        if text and not text.startswith("@"):
            yield text


strings = bytearray()
checks = bytearray()
clusters = bytearray()
cases = bytearray()


def sequence(field):
    return "".join(chr(int(c, 16)) for c in field.split())


def add_case(*texts):
    for text in texts:
        start = len(strings)
        strings.extend(text.encode())
        cases.extend(struct.pack("<2I", start, len(strings)))


# Derive expectations directly from UCD rows without consulting the packed
# lookup tables. Include unchanged outputs on the other three operations.
maps = [{}, {}, {}, {}]
for line in rows("UnicodeData.txt"):
    fields = line.split(";")
    for column, target in [(13, maps[0]), (12, maps[1])]:
        if fields[column]:
            target[sequence(fields[0])] = sequence(fields[column])
for line in rows("SpecialCasing.txt"):
    c, lower, _, upper, condition, *_ = line.split(";")
    if not condition.strip():
        maps[0][sequence(c)] = sequence(lower)
        maps[1][sequence(c)] = sequence(upper)
for line in rows("CaseFolding.txt"):
    c, status, value, *_ = line.split(";")
    if status.strip() in ("C", "F"):
        maps[2][sequence(c)] = sequence(value)
    elif status.strip() == "T":
        maps[3][sequence(c)] = sequence(value)
maps[3] = maps[2] | maps[3]
for c in sorted(set().union(*maps)):
    add_case(c, *(m.get(c, c) for m in maps))
add_case("AΣ", "aς", "AΣ", "aσ", "aσ")
add_case("AΣ’B", "aσ’b", "AΣ’B", "aσ’b", "aσ’b")
for line in rows("NormalizationTest.txt"):
    forms = []
    for field in line.split(";")[:5]:
        start = len(strings)
        strings.extend("".join(chr(int(c, 16)) for c in field.split()).encode())
        forms.append((start, len(strings)))
    for i, (a, b) in enumerate(forms):
        checks.extend(struct.pack("<10I", a, b, *forms[1 if i < 3 else 3],
                                  *forms[2 if i < 3 else 4], *forms[3], *forms[4]))

for line in rows("GraphemeBreakTest.txt"):
    start = len(strings)
    boundaries = []
    for token in line.split():
        if token == "÷":
            boundaries.append(len(strings))
        elif token != "×":
            strings.extend(chr(int(token, 16)).encode())
    for a, b in zip(boundaries, boundaries[1:]):
        clusters.extend(struct.pack("<4I", start, len(strings), a - start, b - start))

with tempfile.TemporaryDirectory() as tmp:
    project = Path(tmp)
    shutil.copytree(root / "data", project / "data")
    (project / "src").mkdir()
    (project / "project.toml").write_text(
        '[package]\nname="unicode-tests"\n[host.cli]\nentry="main::main"\n')
    (project / "strings.txt").write_bytes(strings)
    (project / "checks.bin").write_bytes(checks)
    (project / "clusters.bin").write_bytes(clusters)
    (project / "cases.bin").write_bytes(cases)
    (project / "src/main.mb").write_text((root / "src/unicode.mb").read_text() + """
fn verify(text: borrow string, checks: EmbeddedBytes, at: u32, got: string) -> bool {
    let Some(expected) := text.view(word(checks, at), word(checks, at + 1)) else { return false; };
    got.len() == expected.len() && got.starts_with(expected)
}

fn main() -> u32 {
    let text := embed_text("strings.txt");
    let checks := embed_bytes("checks.bin");
    let clusters := embed_bytes("clusters.bin");
    let cases := embed_bytes("cases.bin");
    loop i in 0..cases.len() / 40 {
        let base := i * 10;
        let Some(c) := text.view(word(cases, base), word(cases, base + 1)) else { return 3; };
        let lo := try try_lowercase(c) else { return 4; };
        let up := try try_uppercase(c) else { return 5; };
        let fold := try try_case_fold(c) else { return 6; };
        let tr := try try_turkic_fold(c) else { return 7; };
        if !verify(text.borrow(), cases, base + 2, lo) { return 5000000 + i; }
        if !verify(text.borrow(), cases, base + 4, up) { return 6000000 + i; }
        if !verify(text.borrow(), cases, base + 6, fold) { return 7000000 + i; }
        if !verify(text.borrow(), cases, base + 8, tr) { return 8000000 + i; }
    }
    loop i in 0..clusters.len() / 16 {
        let base := i * 4;
        let Some(row) := text.view(word(clusters, base), word(clusters, base + 1)) else { return 1; };
        if (next_grapheme(row, word(clusters, base + 2)) ?? 0) != word(clusters, base + 3) { return i + 100; }
    }
    loop i in 0..checks.len() / 40 {
        let base := i * 10;
        let Some(row) := text.view(word(checks, base), word(checks, base + 1)) else { return 2; };
        if !verify(text.borrow(), checks, base + 2, nfc(row)) { return 1000000 + i; }
        if !verify(text.borrow(), checks, base + 4, nfd(row)) { return 2000000 + i; }
        if !verify(text.borrow(), checks, base + 6, nfkc(row)) { return 3000000 + i; }
        if !verify(text.borrow(), checks, base + 8, nfkd(row)) { return 4000000 + i; }
        let a := try try_nfc(row) else { return 9; };
        let b := try try_nfd(row) else { return 10; };
        let c := try try_nfkc(row) else { return 11; };
        let d := try try_nfkd(row) else { return 12; };
        if !verify(text.borrow(), checks, base + 2, a) { return 9000000 + i; }
        if !verify(text.borrow(), checks, base + 4, b) { return 10000000 + i; }
        if !verify(text.borrow(), checks, base + 6, c) { return 11000000 + i; }
        if !verify(text.borrow(), checks, base + 8, d) { return 12000000 + i; }
    }
    0
}
""")
    wasm = project / "suite.wasm"
    subprocess.run([mb, "build", "--core", "--project", project / "project.toml",
                    "--output", wasm], check=True)
    subprocess.run(["node", "-e", """
const bytes = require('node:fs').readFileSync(process.argv[1]);
const code = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports.main();
if (code !== 0) throw Error('conformance failure ' + code);
""", wasm], check=True)
    print(f"{len(clusters)//16} cluster spans, {len(checks)//10} normalization assertions per API family, {2 * (len(checks)//10)} combined")
    print(f"{len(cases)//10} case assertions")
