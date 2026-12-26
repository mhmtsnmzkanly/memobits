// Exercise the public Core Queue API through source and standalone Wasm.
mod common;

#[test]
fn fifo_and_owned_refusal() {
    for allocator in ["fixed", "growable"] {
        for (name, source) in [
            ("fifo", include_str!("fixtures/queue/fifo.mb")),
            ("refusal", include_str!("fixtures/queue/refusal.mb")),
        ] {
            if name == "refusal" && allocator == "growable" {
                continue;
            }
            let project = common::Fixture::new("memobits-queue-fifo");
            let pages = if allocator == "fixed" {
                "fixed_heap_pages=1"
            } else {
                ""
            };
            project.write(
                "project.toml",
                format!(
                    "[package]\nname='queue'\n[host.cli]\nentry='main::main'\nallocator='{allocator}'\n{pages}\n"
                ),
            );
            project.write("src/main.mb", source);
            let checks: Vec<&[&str]> = vec![
                &["run"],
                &["build", "--core", "--output", "queue.wasm"],
                &["run", "queue.wasm"],
            ];
            #[cfg(feature = "wasmtime")]
            let checks: Vec<&[&str]> = checks
                .into_iter()
                .chain([
                    &["run", "--engine", "wasmtime", "queue.wasm"][..],
                    &["build", "--output", "queue.component.wasm"][..],
                    &["run", "queue.component.wasm"][..],
                ])
                .collect();
            for args in checks {
                let output = project.run(args);
                assert!(
                    output.status.success(),
                    "{allocator} {name} {args:?}: {output:?}"
                );
                if args[0] == "run" {
                    assert_eq!(output.stdout, b"Result: i32(42)\n");
                }
            }
        }
    }
}
