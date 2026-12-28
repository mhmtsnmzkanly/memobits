"""Generate little-endian Unicode 17.0 tables from pinned UCD files."""
import hashlib
import itertools
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).parent
DATA = ROOT / "data"
UCD = Path(sys.argv[1])
for row in (ROOT / "sources.sha256").read_text().splitlines():
    digest, name = row.split()
    if hashlib.sha256((UCD / name).read_bytes()).hexdigest() != digest:
        raise ValueError(f"wrong Unicode data for {name}")


def records(name):
    for line in (UCD / name).read_text(encoding="utf8").splitlines():
        body = line.split("#")[0].strip()
        if body:
            yield [s.strip() for s in body.split(";")]


def span(field):
    codes = field.split("..")
    return range(int(codes[0], 16), int(codes[-1], 16) + 1)


def emit(name, data):
    with (DATA / name).open("wb") as dest:
        for row in data:
            dest.write(struct.pack("<" + "I" * len(row), *row))


props = [0] * 0x110000
classes = "Other CR LF Control Extend ZWJ Regional_Indicator Prepend SpacingMark L V T LV LVT".split()
for field, kind in records("GraphemeBreakProperty.txt"):
    for c in span(field):
        props[c] = classes.index(kind)
for field, kind, *extra in records("DerivedCoreProperties.txt"):
    if kind == "InCB":
        for c in span(field):
            props[c] |= ["None", "Consonant", "Extend", "Linker"].index(extra[0]) << 4
for field, kind in records("emoji-data.txt"):
    if kind == "Extended_Pictographic":
        for c in span(field):
            props[c] |= 64

excluded = {c for field, kind, *_ in records("DerivedNormalizationProps.txt")
            if kind == "Full_Composition_Exclusion" for c in span(field)}
mappings = {}
pairs = []
for fields in records("UnicodeData.txt"):
    code = int(fields[0], 16)
    props[code] |= int(fields[3]) << 8
    if fields[5]:
        parts = fields[5].split()
        compat = parts[0].startswith("<")
        seq = [int(x, 16) for x in parts[int(compat):]]
        mappings[code] = compat, seq
        if not compat and len(seq) == 2 and code not in excluded:
            pairs.append((*seq, code))


def expand(code, compatibility):
    if code not in mappings or mappings[code][0] and not compatibility:
        return [code]
    return [x for c in mappings[code][1] for x in expand(c, compatibility)]


ranges = []
start = 0
for value, group in itertools.groupby(props):
    stop = start + sum(1 for _ in group)
    if value:
        ranges.append((start, stop, value))
    start = stop
emit("properties.bin", ranges)
emit("pairs.bin", sorted(pairs))
index, pool = [], []
for code in sorted(mappings):
    offsets = []
    for compat in [False, True]:
        seq = expand(code, compat)
        offsets.append(len(pool))
        pool.extend([len(seq), *seq])
    index.append((code, *offsets))
emit("index.bin", index)
emit("pool.bin", [(x,) for x in pool])

# Unconditional full case conversions and default full case folding.
# Default lowercasing handles Final_Sigma using the original text at run time.
lower, upper, folding = {}, {}, {}
for fields in records("UnicodeData.txt"):
    code = int(fields[0], 16)
    for column, mapping in [(13, lower), (12, upper)]:
        if fields[column]:
            mapping[code] = [int(fields[column], 16)]
for code, lo, _, up, condition, *_ in records("SpecialCasing.txt"):
    if not condition:
        for sequence, mapping in [(lo, lower), (up, upper)]:
            mapping[int(code, 16)] = [int(v, 16) for v in sequence.split()]
for code, status, mapping, *_ in records("CaseFolding.txt"):
    if status in ("C", "F"):
        folding[int(code, 16)] = [int(v, 16) for v in mapping.split()]

flags = bytearray(0x110000)
for field, kind, *_ in records("DerivedCoreProperties.txt"):
    if kind in ("Cased", "Case_Ignorable"):
        for code in span(field):
            flags[code] |= 1 if kind == "Cased" else 2

case_ranges = []
start = 0
for value, group in itertools.groupby(flags):
    stop = start + sum(1 for _ in group)
    if value:
        case_ranges.append((start, stop, value))
    start = stop
emit("case-properties.bin", case_ranges)

# Store mapped UTF-8 once. A nonzero word encodes byte offset and length.
payload = bytearray()
positions = {}
index = []
for code in sorted(lower.keys() | upper.keys() | folding.keys()):
    offsets = []
    for table in (lower, upper, folding):
        seq = table.get(code, [code])
        if seq == [code]:
            offsets.append(0)
            continue
        encoded = "".join(chr(c) for c in seq).encode()
        if encoded not in positions:
            if not 0 < len(encoded) < 16 or len(payload) >= 1 << 28:
                raise ValueError("case mapping exceeds packed index")
            positions[encoded] = (len(payload) << 4) | len(encoded)
            payload.extend(encoded)
        offsets.append(positions[encoded])
    if any(offsets):
        index.append((code, *offsets))
emit("case-index.bin", index)
(DATA / "case-strings.txt").write_bytes(payload)
