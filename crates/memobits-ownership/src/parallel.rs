//! Only immutable, structurally validated functions may be partitioned.
use super::{check_function, loans, Diagnostic, Function, Program};
use std::sync::Mutex;
use std::thread;

const MIN_CHUNK: usize = 128;
static ACTIVE: Mutex<()> = Mutex::new(());

fn workers(count: usize, available: usize) -> usize {
    (count / MIN_CHUNK).min(available).clamp(1, 3)
}

pub(super) fn check(program: &Program) -> Option<Vec<Diagnostic>> {
    let count = program.functions.len();
    if count < MIN_CHUNK * 2 {
        return None;
    }
    // A large generated module can be mostly constant getters plus one
    // expensive entry point. Extra threads cannot divide that entry point.
    let substantial = program
        .functions
        .iter()
        .filter(|f| f.values.len() + f.locals.len() + f.blocks.len() >= 5)
        .take(MIN_CHUNK)
        .count();
    if substantial < MIN_CHUNK {
        return None;
    }
    let n = workers(count, thread::available_parallelism().ok()?.get());
    // Concurrent clients retain their calling threads. Only one check may
    // start extra workers. The permit protects no shared data.
    if n == 1 {
        return None;
    }
    let _permit = ACTIVE.try_lock().ok()?;
    Some(partition(program, n))
}

fn analyze(program: &Program, functions: &[Function]) -> (Vec<Diagnostic>, Vec<Diagnostic>) {
    let mut moves = Vec::new();
    let mut conflicts = Vec::new();
    for function in functions {
        moves.extend(check_function(function));
        conflicts.extend(loans::check_function(program, function));
    }
    (moves, conflicts)
}

fn partition(program: &Program, workers: usize) -> Vec<Diagnostic> {
    thread::scope(|scope| {
        let mut chunks = program
            .functions
            .chunks(program.functions.len().div_ceil(workers));
        let first = chunks.next().unwrap();
        let pending = chunks
            .map(|chunk| {
                let handle =
                    thread::Builder::new().spawn_scoped(scope, move || analyze(program, chunk));
                (chunk, handle)
            })
            .collect::<Vec<_>>();
        let (mut moves, mut conflicts) = analyze(program, first);
        // Join in source order. Never rerun a worker that panicked.
        for (chunk, handle) in pending {
            let (m, c) = match handle {
                Ok(worker) => worker
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                Err(_) => analyze(program, chunk),
            };
            moves.extend(m);
            conflicts.extend(c);
        }
        moves.extend(conflicts);
        moves
    })
}

#[test]
fn worker_budget_respects_small_and_single_cpu_builds() {
    assert_eq!(workers(255, 8), 1);
    assert_eq!(workers(256, 8), 2);
    assert_eq!(workers(1400, 1), 1);
    assert_eq!(workers(1400, 2), 2);
    assert_eq!(workers(1400, 16), 3);
}
