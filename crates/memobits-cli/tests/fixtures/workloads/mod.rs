//! Fixed workloads have independent host-side oracles and identical transcripts
//! under Wasmi and Wasmtime. Keep extended runs out of the fast suite.
use super::{assert_fixed_layout, Fixture};
use std::fs;

fn compare(f: &Fixture, project: &str, expected: u32, fixed: bool) {
    let artifact = project.replace("project.toml", "guest.wasm");
    let build = f.run(&[
        "build",
        "--core",
        "--project",
        project,
        "--output",
        &artifact,
    ]);
    assert!(build.status.success(), "{build:?}");
    if fixed {
        let bytes = fs::read(f.0.join(&artifact)).unwrap();
        assert_fixed_layout(&bytes, 1);
    }
    for command in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let out = f.run(&["run", "--engine", command, &artifact]);
        assert!(out.status.success(), "{project} {command}: {out:?}");
        assert!(out.stderr.is_empty(), "{out:?}");
        assert_eq!(
            out.stdout,
            format!("Result: i32({expected})\n").as_bytes(),
            "{project} {command}"
        );
    }
}

#[test]
fn two_clients_share_the_same_http_source_with_independent_middleware() {
    let f = Fixture::new("router-clients");
    f.write(
        "router/project.toml",
        include_str!("../http_router/project.toml"),
    );
    f.write(
        "router/src/router.mb",
        include_str!("../http_router/src/router.mb"),
    );
    // Each result concatenates three status codes: report, missing, malformed.
    for (client, allow, expected) in [("public", true, 200404400), ("private", false, 403403400)] {
        let project = format!("{client}/project.toml");
        f.write(
            &project,
            format!(
                r#"[package]
name = "{client}"
[host.cli]
entry = "main::main"
[dependencies.reports]
type = "source"
path = "../router"
import = ["router::dispatch"]
"#
            ),
        );
        f.write(
            format!("{client}/src/main.mb"),
            format!(
                "const ALLOW: bool = {allow};\n{}",
                include_str!("consumer.mb")
            ),
        );
        compare(&f, &project, expected, false);
    }
}

fn fold(digest: u32, value: u32) -> u32 {
    (digest * 31 + value) % 1_000_003
}

// Enumerate every subset independently of the guest's dynamic program.
fn optima() -> [u32; 33] {
    let items = [
        (2, 3),
        (3, 4),
        (4, 8),
        (5, 8),
        (7, 10),
        (9, 13),
        (11, 18),
        (13, 20),
    ];
    let mut best = [0u32; 33];
    for mask in 0..256 {
        let (mut weight, mut value) = (0, 0);
        for (bit, (w, v)) in items.iter().enumerate() {
            if mask & (1 << bit) != 0 {
                weight += w;
                value += v;
            }
        }
        for slot in best.iter_mut().skip(weight) {
            *slot = (*slot).max(value);
        }
    }
    best
}

// Reference the guest List machine with a fixed array and a stack pointer.
fn trace(mut seed: u32) -> u32 {
    let mut cells = [0u32; 32];
    let mut sp = 0;
    for _ in 0..128 {
        seed = (seed * 251 + 17) % 65521;
        match (seed % 4, sp) {
            (_, 0) | (0, 1..=31) => {
                cells[sp] = seed;
                sp += 1;
            }
            (1, 1..=31) => {
                cells[sp] = cells[sp - 1];
                sp += 1;
            }
            (2, 2..) => {
                sp -= 1;
                cells[sp - 1] = (cells[sp - 1] + cells[sp]) % 65521;
            }
            _ => sp -= 1,
        }
    }
    cells[..sp].iter().rev().copied().fold(sp as u32, fold)
}

fn bounded(rounds: u32) {
    let best = optima();
    let solver = (0..rounds)
        .map(|r| best[r as usize % best.len()])
        .fold(0, fold);
    let machine = (0..rounds).map(trace).fold(0, fold);
    for (guest, expected) in [
        (include_str!("solver.mb"), solver),
        (include_str!("machine.mb"), machine),
    ] {
        let f = Fixture::new("fixed-workload");
        f.write("project.toml", "[package]\nname='bounded'\n[host.cli]\nentry='main::main'\nallocator='fixed'\nfixed_heap_pages=1\n");
        f.write(
            "src/main.mb",
            format!("const ROUNDS: u32 = {rounds};\n{guest}"),
        );
        let tests = f.run(&["test"]);
        assert!(tests.status.success(), "{tests:?}");
        compare(&f, "project.toml", expected, true);
    }
}

#[test]
fn fixed_solver_and_seeded_machine_match_independent_oracles() {
    bounded(66);
}

#[test]
#[ignore = "extended workload: run separately with one test thread"]
fn extended_fixed_workloads() {
    bounded(4096);
}
