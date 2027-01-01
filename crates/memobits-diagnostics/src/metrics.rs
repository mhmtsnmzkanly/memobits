//! Opt-in, exclusive measurements for one synchronous compiler invocation.
//! Count allocator requests from all threads during a scope, including workers.
//! Only the initiating thread opens timed scopes. No allocation in the hooks.
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

static CALLS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);

pub fn allocated(bytes: usize) {
    CALLS.fetch_add(1, Relaxed);
    BYTES.fetch_add(bytes as u64, Relaxed);
}

#[derive(Clone, Copy, Debug)]
pub enum Phase {
    Driver,
    Resolve,
    Lex,
    Parse,
    Semantics,
    Lower,
    Verify,
    Ownership,
    Wasm,
    Encode,
    Package,
    Publish,
}
use Phase::*;
const PHASES: [Phase; 12] = [
    Driver, Resolve, Lex, Parse, Semantics, Lower, Verify, Ownership, Wasm, Encode, Package,
    Publish,
];

#[derive(Clone, Copy, Default)]
struct Sample {
    ns: u128,
    calls: u64,
    bytes: u64,
}
struct Active {
    phase: Phase,
    time: Instant,
    calls: u64,
    bytes: u64,
}
thread_local! {
    static ACTIVE: Cell<Option<Active>> = const {Cell::new(None)};
    static TOTALS: [Cell<Sample>;PHASES.len()] = std::array::from_fn(|_| Cell::default());
}

fn switch(next: Option<Phase>) -> Option<Phase> {
    let time = Instant::now();
    let calls = CALLS.load(Relaxed);
    let bytes = BYTES.load(Relaxed);
    let old = ACTIVE.with(|current| {
        current.replace(next.map(|phase| Active {
            phase,
            time,
            calls,
            bytes,
        }))
    })?;
    TOTALS.with(|totals| {
        let slot = &totals[old.phase as usize];
        let mut sample = slot.get();
        sample.ns += time.duration_since(old.time).as_nanos();
        sample.calls += calls - old.calls;
        sample.bytes += bytes - old.bytes;
        slot.set(sample);
    });
    Some(old.phase)
}

pub struct Guard(Phase);
impl Drop for Guard {
    fn drop(&mut self) {
        switch(Some(self.0));
    }
}
pub fn enter(phase: Phase) -> Option<Guard> {
    ACTIVE.with(|active| {
        let old = active.take()?;
        active.set(Some(old));
        switch(Some(phase)).map(Guard)
    })
}

pub struct Report;
pub fn start() -> Report {
    TOTALS.with(|totals| {
        for slot in totals {
            slot.set(Sample::default());
        }
    });
    switch(Some(Driver));
    Report
}
impl Drop for Report {
    fn drop(&mut self) {
        switch(None);
        TOTALS.with(|totals| {
            for (phase, slot) in PHASES.iter().zip(totals) {
                let s = slot.get();
                eprintln!("mb-phase {phase:?} {} {} {}", s.ns, s.calls, s.bytes);
            }
        });
    }
}
