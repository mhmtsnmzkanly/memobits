//! Private Wasm storage experiment. The host models allocation and owner destruction.
use std::collections::{BTreeMap, BTreeSet};
use wasmi::{Caller, Engine, Instance, Linker, Module, Store};

#[derive(Default)]
struct Heap {
    free: BTreeMap<i32, i32>,
    allocated: BTreeMap<i32, i32>,
    dropped: Vec<i32>,
    live_owners: BTreeSet<i32>,
    allocations: usize,
    peak: i32,
    fail: bool,
}
impl Heap {
    fn new() -> Self {
        Self {
            free: [(8, 65528)].into(),
            ..Self::default()
        }
    }
    fn alloc(&mut self, bytes: i32) -> i32 {
        if self.fail {
            return 0;
        }
        let Some((&start, &size)) = self.free.iter().find(|(_, size)| **size >= bytes) else {
            return 0;
        };
        self.free.remove(&start);
        if size > bytes {
            self.free.insert(start + bytes, size - bytes);
        }
        assert!(self.allocated.insert(start, bytes).is_none());
        self.allocations += 1;
        self.peak = self.peak.max(self.allocated.values().sum());
        start
    }
    fn extend(&mut self, start: i32, old: i32, new: i32) -> i32 {
        if self.fail || self.allocated.get(&start) != Some(&old) {
            return 0;
        }
        let Some(size) = self.free.get(&(start + old)).copied() else {
            return 0;
        };
        let extra = new - old;
        if size < extra {
            return 0;
        }
        self.free.remove(&(start + old));
        if size > extra {
            self.free.insert(start + new, size - extra);
        }
        self.allocated.insert(start, new);
        self.peak = self.peak.max(self.allocated.values().sum());
        1
    }
    fn release(&mut self, start: i32, bytes: i32) {
        assert_eq!(self.allocated.remove(&start), Some(bytes));
        let mut begin = start;
        let mut size = bytes;
        if let Some((&p, &n)) = self.free.range(..start).next_back() {
            if p + n == start {
                self.free.remove(&p);
                begin = p;
                size += n;
            }
        }
        if let Some(n) = self.free.remove(&(begin + size)) {
            size += n;
        }
        self.free.insert(begin, size);
    }
}
struct Ring {
    store: Store<Heap>,
    instance: Instance,
}
impl Ring {
    fn new(owned: bool) -> Self {
        let engine = Engine::default();
        let bytes = wat::parse_str(include_str!("fixtures/dense-ring.wat")).unwrap();
        let module = Module::new(&engine, &bytes[..]).unwrap();
        let mut linker = Linker::<Heap>::new(&engine);
        linker
            .func_wrap("host", "alloc", |mut c: Caller<'_, Heap>, n: i32| {
                c.data_mut().alloc(n)
            })
            .unwrap();
        linker
            .func_wrap(
                "host",
                "extend",
                |mut c: Caller<'_, Heap>, p: i32, old: i32, new: i32| {
                    c.data_mut().extend(p, old, new)
                },
            )
            .unwrap();
        linker
            .func_wrap("host", "free", |mut c: Caller<'_, Heap>, p: i32, n: i32| {
                c.data_mut().release(p, n)
            })
            .unwrap();
        linker
            .func_wrap("host", "drop", |mut c: Caller<'_, Heap>, id: i32| {
                assert!(
                    c.data_mut().live_owners.remove(&id),
                    "double or invalid drop"
                );
                c.data_mut().dropped.push(id);
            })
            .unwrap();
        let mut store = Store::new(&engine, Heap::new());
        let instance = linker.instantiate_and_start(&mut store, &module).unwrap();
        instance
            .get_typed_func::<i32, ()>(&store, "init")
            .unwrap()
            .call(&mut store, owned as i32)
            .unwrap();
        Self { store, instance }
    }
    fn unary(&mut self, name: &str, n: i32) -> i32 {
        self.instance
            .get_typed_func::<i32, i32>(&self.store, name)
            .unwrap()
            .call(&mut self.store, n)
            .unwrap()
    }
    fn push(&mut self, a: i32, b: i32) -> bool {
        self.instance
            .get_typed_func::<(i32, i32), i32>(&self.store, "push")
            .unwrap()
            .call(&mut self.store, (a, b))
            .unwrap()
            != 0
    }
    fn pop(&mut self) -> Option<(i32, i32)> {
        let (a, b, ok) = self
            .instance
            .get_typed_func::<(), (i32, i32, i32)>(&self.store, "pop")
            .unwrap()
            .call(&mut self.store, ())
            .unwrap();
        (ok != 0).then_some((a, b))
    }
    fn clear(&mut self) {
        self.instance
            .get_typed_func::<(), ()>(&self.store, "clear")
            .unwrap()
            .call(&mut self.store, ())
            .unwrap();
    }
    fn owner(&mut self, id: i32) {
        assert!(self.store.data_mut().live_owners.insert(id));
    }
}
#[test]
fn wrapped_growth_transfers_owners_and_cleans_only_live_slots() {
    let mut ring = Ring::new(true);
    assert_eq!(ring.unary("reserve", 4), 1);
    for id in 1..=4 {
        ring.owner(id);
        assert!(ring.push(id, id * 10));
    }
    for id in 1..=2 {
        assert_eq!(ring.pop(), Some((id, id * 10)));
        assert!(ring.store.data_mut().live_owners.remove(&id));
    }
    for id in 5..=6 {
        ring.owner(id);
        assert!(ring.push(id, id * 10));
    }
    ring.store.data_mut().fail = true;
    assert_eq!(ring.unary("reserve", 8), 0);
    ring.owner(7);
    assert!(!ring.push(7, 70));
    assert!(ring.store.data_mut().live_owners.remove(&7));
    ring.store.data_mut().fail = false;
    assert_eq!(ring.unary("reserve", 8), 1);
    assert_eq!(ring.pop(), Some((3, 30)));
    assert!(ring.store.data_mut().live_owners.remove(&3));
    // Early exit from a consumer leaves the remaining owners in the ring.
    ring.clear();
    assert_eq!(ring.store.data().dropped, [4, 5, 6]);
    assert!(ring.store.data().live_owners.is_empty());
    assert!(ring.store.data().allocated.is_empty());
    ring.clear();
}
#[test]
fn wrapped_cleanup_and_reuse() {
    let mut ring = Ring::new(true);
    assert_eq!(ring.unary("reserve", 3), 1);
    for id in 1..=3 {
        ring.owner(id);
        assert!(ring.push(id, 0));
    }
    assert_eq!(ring.pop(), Some((1, 0)));
    assert!(ring.store.data_mut().live_owners.remove(&1));
    ring.owner(4);
    assert!(ring.push(4, 0));
    ring.clear();
    assert_eq!(ring.store.data().dropped, [2, 3, 4]);
    assert!(ring.store.data().live_owners.is_empty());
}
#[test]
fn scalar_ring_reuses_one_allocation() {
    let mut ring = Ring::new(false);
    assert_eq!(ring.unary("reserve", 64), 1);
    for n in 0..64 {
        assert!(ring.push(n, 0));
    }
    for n in 0..10000 {
        assert_eq!(ring.pop(), Some((n, 0)));
        assert!(ring.push(n + 64, 0));
    }
    assert_eq!(ring.store.data().allocations, 1);
    assert_eq!(ring.store.data().peak, 256);
    ring.clear();
    assert!(ring.store.data().dropped.is_empty());
    assert!(ring.store.data().allocated.is_empty());
}
#[test]
fn tail_growth_and_fragmented_relocation() {
    let mut ring = Ring::new(false);
    assert_eq!(ring.unary("reserve", 4), 1);
    for n in 0..4 {
        assert!(ring.push(n, 0));
    }
    assert_eq!(ring.unary("reserve", 8), 1);
    assert_eq!(ring.store.data().allocations, 1);
    assert_eq!(ring.store.data().peak, 32);
    // A neighboring allocation prevents further in-place extension.
    let neighbor = ring.store.data_mut().alloc(16);
    assert_ne!(neighbor, 0);
    assert_eq!(ring.unary("reserve", 16), 1);
    assert_eq!(ring.store.data().allocations, 3);
    assert_eq!(ring.store.data().peak, 112);
    for n in 0..4 {
        assert_eq!(ring.pop(), Some((n, 0)));
    }
    ring.clear();
    ring.store.data_mut().release(neighbor, 16);
    assert_eq!(ring.store.data().free, [(8, 65528)].into());
}
#[test]
fn failed_reserve_preserves_wrapped_ring_and_limits() {
    let mut ring = Ring::new(false);
    assert_eq!(ring.unary("reserve", 3), 1);
    for n in 0..3 {
        assert!(ring.push(n, 0));
    }
    assert_eq!(ring.pop(), Some((0, 0)));
    assert!(ring.push(3, 0));
    assert_eq!(ring.unary("reserve", -1), 0);
    ring.store.data_mut().fail = true;
    assert_eq!(ring.unary("reserve", 6), 0);
    assert_eq!(
        ring.instance
            .get_typed_func::<(), i32>(&ring.store, "len")
            .unwrap()
            .call(&mut ring.store, ())
            .unwrap(),
        3
    );
    ring.store.data_mut().fail = false;
    for n in 1..4 {
        assert_eq!(ring.pop(), Some((n, 0)));
    }
    ring.clear();
}

#[test]
fn layout_cannot_change_after_reservation() {
    let mut ring = Ring::new(false);
    assert_eq!(ring.unary("reserve", 2), 1);
    let init = ring
        .instance
        .get_typed_func::<i32, ()>(&ring.store, "init")
        .unwrap();
    assert!(init.call(&mut ring.store, 1).is_err());
    assert!(ring.push(42, 0));
    assert_eq!(ring.pop(), Some((42, 0)));
    ring.clear();
}
