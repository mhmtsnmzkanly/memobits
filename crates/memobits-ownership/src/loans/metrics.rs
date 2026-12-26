//! Test-only counts for comparing ownership analysis representations.

use std::cell::Cell;

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Counts {
    /// Live bits across stored instruction boundaries.
    pub(super) live_slots: usize,
    /// Entries copied by explicit state-vector clones during propagation and replay.
    pub(super) cloned_state_entries: usize,
    /// State slots visited while building active-loan sets.
    pub(super) active_scan_slots: usize,
    /// Whole-graph provenance fixed-point iterations, including the final pass.
    pub(super) convergence_rounds: usize,
}

thread_local! {
    static COUNTS: Cell<Counts> = Cell::new(Counts::default());
}

pub(super) fn record(update: impl FnOnce(&mut Counts)) {
    COUNTS.with(|counts| {
        let mut value = counts.get();
        update(&mut value);
        counts.set(value);
    });
}

pub(super) fn take() -> Counts {
    COUNTS.with(|counts| counts.replace(Counts::default()))
}
