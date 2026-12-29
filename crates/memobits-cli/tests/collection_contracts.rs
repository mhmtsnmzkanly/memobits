//! G5 comparison of ordinary interfaces with custom collection operators.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn checked_access_and_early_cursor_exit_preserve_state() {
    let f = app_fixture("collection-contracts", "window");
    assert_eq!(
        f.result(
            r#"
const WIDTH: u32 = 3;
interface ReadAt { fn at(borrow self, index: u32) -> u32?; }
interface WriteAt { fn put(share self, index: u32, value: u32) -> bool; }
type Window { items: array<u32, WIDTH>, cursor: u32 } extend {
    fn ReadAt::at(borrow self, index: u32) -> u32? {
        if index >= WIDTH { return None; }
        Some(self.items[index])
    }
    fn WriteAt::put(share self, index: u32, value: u32) -> bool {
        if index >= WIDTH { return false; }
        self.items[index] = value;
        true
    }
    fn next(share self) -> u32? {
        let value := self.ReadAt::at(self.cursor)?;
        self.cursor += 1;
        Some(value)
    }
}
fn read<T>(source: borrow T, index: u32) -> u32? where T: ReadAt {
    source.ReadAt::at(index)
}
fn main() -> i32 {
    var w := Window { items: [10, 20, 30], cursor: 0 };
    assert(!w.WriteAt::put(3, 1));
    assert(w.WriteAt::put(1, 32));
    assert((read(w.borrow(), 3) ?? 99) == 99);
    var total: u32 = 0;
    loop let Some(value) := w.next() {
        total += value;
        if loop_counter == 1 { break; }
    }
    assert(w.cursor == 2);
    assert(w.WriteAt::put(2, 42));
    assert((w.next() ?? 0) == total);
    assert((w.next() ?? 0) == 0);
    total as i32
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn checked_access_does_not_disable_static_array_bounds() {
    let f = app_fixture("collection-bounds", "window");
    f.rejects(
        "type Window { data: array<i32, 3> } fn main() -> i32 { let w := Window { data: [1, 2, 3] }; w.data[3] }",
        "TE008",
        "out of bounds for length 3",
    );
}

#[test]
fn core_collection_clear_requires_exclusive_access() {
    let f = app_fixture("collection-clear-access", "queue");
    f.rejects(
        "fn main() -> i32 { let queue: Queue<string> = Queue::new(); queue.clear(); 42 }",
        "BE005",
        "cannot create Share access to an immutable owner",
    );
}

#[test]
fn map_refusal_preserves_owners_and_clear_reuses_storage() {
    for (policy, fixed) in [
        ("allocator='fixed'\nfixed_heap_pages=1", true),
        ("allocator='growable'", false),
    ] {
        let f = app_fixture("map-reuse", "owners");
        f.write(
            "project.toml",
            format!(
            "[package]\nname='owners'\n[host.cli]\nentry='app::main'\nstack_size=16384\n{policy}\n"
        ),
        );
        // Keep most of one page live. Growing a full map requires a second
        // allocation, while replacing an entry and reusing a slot do not.
        let source = r#"
fn main() -> i32 {
    let pressure: List<u32> = List::with_capacity(13500);
    var map: IntMap<string> = IntMap::with_capacity(256);
    let cap := map.capacity();
    loop i in 0..cap { map.put(i, "old"); }
    let refused := map.try_put(cap, "retry".concat(" me"));
    assert(refused.is_some() == FIXED);
    if FIXED {
        assert(map.len() == cap);
        assert(!map.contains(cap));
        assert(map.capacity() == cap);
    } else {
        assert(map.len() == cap + 1);
        assert(map.contains(cap));
    }
    assert(map.try_put(0, "changed".concat("!")).is_none());
    assert((map.take(0) ?? "").starts_with("changed!"));
    let owner := refused ?? (map.take(cap) ?? "");
    assert(owner.starts_with("retry me"));
    let retained := map.capacity();
    map.clear();
    assert(map.len() == 0);
    assert(map.capacity() == retained);
    assert(map.try_put(42, owner).is_none());
    assert((map.take(42) ?? "").starts_with("retry me"));
    assert(pressure.capacity() >= 13500);
    42
}
"#
        .replace("FIXED", if fixed { "true" } else { "false" });
        assert_eq!(f.result(&source), "Result: i32(42)");
    }
}

#[test]
fn take_requires_exclusive_access_and_returns_the_first_equal_owner() {
    let f = app_fixture("take-access", "owners");
    f.rejects(
        "fn main() -> i32 { let map: IntMap<string> = IntMap::new(); map.take(0); 42 }",
        "BE005",
        "cannot create Share access to an immutable owner",
    );
    assert_eq!(
        f.result(
            r#"
type Ticket { id: u32, name: string }
extend Ticket of KeyEquality {
    type Other = Self;
    fn key_eq(borrow self, other: borrow Ticket) -> bool { self.id == other.id }
}
fn main() -> i32 {
    var tickets: EqSet<Ticket> = EqSet::new();
    let query := Ticket { id: 1, name: "query" };
    assert(tickets.insert(Ticket { id: 1, name: "first".concat(" owner") }));
    let (added, refused) := tickets.try_insert(Ticket { id: 1, name: "duplicate" });
    assert(!added);
    assert(refused.is_none());
    let first := tickets.take(query.borrow());
    assert(tickets.take(query.borrow()).is_none());
    assert(tickets.insert(Ticket { id: 2, name: "next".concat(" owner") }));
    tickets.clear();
    assert(tickets.len() == 0);
    match first {
        Some(ticket) => { assert(ticket.name.starts_with("first owner")); 42 },
        None => 0,
    }
}
"#
        ),
        "Result: i32(42)"
    );
}
