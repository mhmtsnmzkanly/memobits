// Exercise the public Core Queue API and the benchmark prototypes through
// source and standalone Wasm. Prototype fixtures share the same oracle.
mod common;

const VARIANTS: &[(&str, &str, &str)] = &[
    ("core", "Queue", ""),
    (
        "ring",
        "RingQueue",
        include_str!("../../../benchmarks/queue-ring.mb"),
    ),
    (
        "stacks",
        "StackQueue",
        include_str!("../../../benchmarks/queue-stacks.mb"),
    ),
    (
        "segments",
        "SegQueue",
        include_str!("../../../benchmarks/queue-segments.mb"),
    ),
];

fn source_for(prefix: &str, queue_type: &str, source: &str) -> String {
    format!(
        "{prefix}\n{}",
        source
            .replace("Queue<", &format!("{queue_type}<"))
            .replace("Queue::", &format!("{queue_type}::"))
    )
}

#[test]
fn fifo_and_owned_refusal() {
    for &(variant, queue_type, prefix) in VARIANTS {
        for allocator in ["fixed", "growable"] {
            let mut fixtures = vec![
                ("fifo", include_str!("fixtures/queue/fifo.mb")),
                ("refusal", include_str!("fixtures/queue/refusal.mb")),
                ("owned", include_str!("fixtures/queue/owned.mb")),
                ("trace", include_str!("fixtures/queue/trace.mb")),
            ];
            if variant == "segments" {
                fixtures.push((
                    "segments_growth",
                    include_str!("fixtures/queue/segments_growth.mb"),
                ));
            }
            if variant == "segments" && allocator == "fixed" {
                fixtures.push((
                    "segments_pressure",
                    include_str!("fixtures/queue/segments_pressure.mb"),
                ));
            }
            if variant == "stacks" && allocator == "fixed" {
                fixtures.push((
                    "pressure",
                    include_str!("fixtures/queue/stacks_pressure.mb"),
                ));
            }
            for (name, source) in fixtures {
                // The 2730-element fixtures depend on flat allocation geometry.
                // Segments uses its own one-page pressure and ownership fixture.
                if matches!(name, "refusal" | "owned")
                    && (allocator == "growable" || variant == "segments")
                {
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
                project.write("src/main.mb", source_for(prefix, queue_type, source));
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
                        "{variant} {allocator} {name} {args:?}: {output:?}"
                    );
                    if args[0] == "run" {
                        assert_eq!(output.stdout, b"Result: i32(42)\n");
                    }
                }
            }
        }
    }
}

#[test]
fn visitor_cannot_mutate_or_consume_borrowed_elements() {
    for &(variant, queue_type, prefix) in VARIANTS {
        for (source, diagnostic) in [
            (include_str!("fixtures/queue/borrow_rejected.mb"), "BE005"),
            (include_str!("fixtures/queue/consume_rejected.mb"), "TE017"),
        ] {
            let project = common::Fixture::new("memobits-queue-borrow");
            project.write(
                "project.toml",
                "[package]\nname='queue'\n[host.cli]\nentry='main::main'\nallocator='growable'\n",
            );
            project.write("src/main.mb", source_for(prefix, queue_type, source));
            let output = project.run(&["check", "ownership-project"]);
            assert!(!output.status.success(), "{variant}: {output:?}");
            assert!(
                String::from_utf8_lossy(&output.stderr).contains(diagnostic),
                "{variant}: {output:?}"
            );
        }
    }
}
