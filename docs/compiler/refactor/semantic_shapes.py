"""Generate independent Phase 4 semantic benchmark projects.

Usage: python3 semantic_shapes.py /path/to/new-directory
The destination must not exist. No compiler or build tools are invoked.
"""

import argparse
from pathlib import Path


def project(root, name, sources):
    directory = root / name
    source_dir = directory / "src"
    source_dir.mkdir(parents=True)
    (directory / "project.toml").write_text(
        f"[package]\nname = '{name}'\nversion = '0.1.0'\n"
        "[host.cli]\nentry = 'main::main'\n",
        encoding="utf-8",
    )
    for name, source in sources.items():
        (source_dir / f"{name}.mb").write_text(source, encoding="utf-8")


def locals_shape():
    statements = ["    let v0 := 0;"]
    statements.extend(f"    let v{i} := v{i - 1} + 1;" for i in range(1, 2000))
    return {"main": "fn main() -> i32 {\n" + "\n".join(statements) + "\n    v1999\n}\n"}


def modules_shape():
    sources = {}
    imports = []
    statements = ["    let start := 0;"]
    previous = "start"
    for i in range(30):
        name = f"module{i}"
        sources[name] = (
            "pub fn identity<T>(value: T) -> T { value }\n"
            "pub fn increment(value: i32) -> i32 { value + 1 }\n"
        )
        imports.append(f"use {name};")
        statements.append(f"    let result{i} := {name}::identity({name}::increment({previous}));")
        previous = f"result{i}"
    sources["main"] = (
        "\n".join(imports) + "\nfn main() -> i32 {\n"
        + "\n".join(statements) + f"\n    {previous}\n}}\n"
    )
    return sources


def types_shape():
    # Const arguments distinguish nominal instances without deeply nested types.
    # Repeated signatures exercise lookup of the same nominal and tuple types.
    lines = ["type Cell<const N: u32> { data: array<u8, N> }"]
    for size in range(1, 201):
        ty = f"(Cell<{size}>, i32)"
        for repeat in range(3):
            lines.append(f"fn relay{size}_{repeat}(value: {ty}) -> {ty} {{ value }}")
    lines.append("fn main() -> i32 { 0 }")
    return {"main": "\n".join(lines) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new output directory")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    for name, shape in (("locals", locals_shape), ("modules", modules_shape), ("types", types_shape)):
        project(args.output, name, shape())


if __name__ == "__main__":
    main()
