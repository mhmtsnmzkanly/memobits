//! Out-of-line cleanup of recursive and repeatedly nested owner types.
//!
//! A type that reaches itself through a `List` or `Box` element (a tree whose
//! nodes hold boxed children) cannot have its release code emitted inline: the
//! type-directed walk would never end. Even acyclic types can require
//! exponentially many inline visits when the same child appears repeatedly.
//! Each selected type gets two private Wasm helpers. One releases its owners
//! and one clears only moved descriptors, without touching the new owners.
//!
//! The release never recurses per node. `release_T` walks the value's own
//! fields inline ("work mode"); a `List` (or box) position whose element
//! reaches a shared cleanup helper is *deferred*. Its descriptor is
//! pushed on an intrusive worklist and the shared `drain` function pops and
//! processes the items in a loop.
//!
//! * One worklist (a Wasm global holding the head, 0 when empty) exists per
//!   deferral kind (container + element type).
//! * A deferred List item is its 12-byte descriptor. A heap List block always
//!   has `data == allocation + HEADER_BYTES`, so the `data` word is free to be
//!   the link while the item waits and is restored when it is popped. A
//!   descriptor with no allocation owns nothing and is not pushed.
//! * Releasing never allocates, so the memory of a block freed early (header
//!   words only are touched by the free list) still holds the descriptors
//!   that were deferred out of it.
//! * `drain` runs `loop { pop one item of any kind; walk its elements inline
//!   (pushing deeper items); free its block }` until every list is empty.
//!
//! Only outer release sites call `drain`. Helpers may call other helpers for
//! inline fields, whose type graph is acyclic. Container edges to helpers
//! are always deferred in work mode, so call depth is independent of the
//! runtime number of nodes. Links live in dead descriptors.

use super::*;
use std::cell::{Cell, RefCell};

struct Table {
    ids: Vec<u32>,
    base: u32,
    first_head: u32,
}

thread_local! {
    static TABLE: RefCell<Option<Table>> = const { RefCell::new(None) };
    static WORK: Cell<bool> = const { Cell::new(false) };
    /// Deferred container kinds (is a box, element type), in registration order.
    static KINDS: RefCell<Vec<(bool, Type)>> = const { RefCell::new(Vec::new()) };
}

// Training counters follow the five fixed globals. Deferred kinds are
// discovered during emission, so their worklists must follow all counters.
fn worklist_head(index: usize) -> u32 {
    TABLE.with(|table| {
        table
            .borrow()
            .as_ref()
            .expect("installed cleanup table")
            .first_head
            + index as u32
    })
}

/// Keep short acyclic walks inline. Share a larger walk if multiple fields
/// refer to its root. Count occurrences up to the cutoff, including duplicate
/// paths but never expanding the full tree just to choose the helpers.
fn large_walk(edges: &[Vec<u32>], id: u32) -> bool {
    const INLINE_NODES: usize = 16;
    let mut pending = vec![id];
    for _ in 0..INLINE_NODES {
        let Some(next) = pending.pop() else {
            return false;
        };
        let children = &edges[next as usize];
        if children.len() + pending.len() > INLINE_NODES {
            return true;
        }
        pending.extend(children);
    }
    !pending.is_empty()
}

/// Choose cyclic and shared owner types in deterministic type-id order.
pub(super) fn cleanup_types(types: &[TypeDef], layouts: &[StructLayout]) -> Vec<u32> {
    fn children(ty: &Type, out: &mut Vec<u32>) {
        match ty {
            Type::Struct(id) | Type::Enum(id) => out.push(id.0),
            Type::Array { len: 0, .. } => {}
            Type::Array { element, .. } | Type::List(element) | Type::Box(element) => {
                children(element, out)
            }
            _ => {}
        }
    }
    let direct = |id: u32| {
        let mut out = Vec::new();
        match types.get(id as usize).map(|definition| &definition.kind) {
            Some(TypeDefKind::Struct { fields }) => {
                for field in fields {
                    children(&field.ty, &mut out);
                }
            }
            Some(TypeDefKind::Enum { variants }) => {
                for payload in variants.iter().flat_map(|variant| &variant.payload) {
                    children(payload, &mut out);
                }
            }
            None => {}
        }
        out
    };
    let edges: Vec<_> = (0..types.len() as u32).map(direct).collect();
    let mut incoming = vec![0usize; types.len()];
    for &child in edges.iter().flatten() {
        incoming[child as usize] += 1;
    }
    (0..types.len() as u32)
        .filter(|id| layouts[*id as usize].has_string_fields())
        .filter(|id| {
            if incoming[*id as usize] > 1 && large_walk(&edges, *id) {
                return true;
            }
            let mut seen = HashSet::new();
            let mut pending = edges[*id as usize].clone();
            while let Some(next) = pending.pop() {
                if next == *id {
                    return true;
                }
                if seen.insert(next) {
                    pending.extend(&edges[next as usize]);
                }
            }
            false
        })
        .collect()
}

/// Keep the table installed for the duration of one encode; dropped on exit.
pub(super) struct Installed;

impl Drop for Installed {
    fn drop(&mut self) {
        TABLE.with(|table| *table.borrow_mut() = None);
        WORK.with(|work| work.set(false));
        KINDS.with(|kinds| kinds.borrow_mut().clear());
    }
}

pub(super) fn install(ids: Vec<u32>, base: u32, counters: u32) -> Installed {
    TABLE.with(|table| {
        *table.borrow_mut() = Some(Table {
            ids,
            base,
            first_head: 5 + counters,
        })
    });
    WORK.with(|work| work.set(false));
    KINDS.with(|kinds| kinds.borrow_mut().clear());
    Installed
}

/// Each selected type has two consecutive functions, release then clear.
pub(super) fn function_index(ty: &Type, release: bool) -> Option<u32> {
    let (Type::Struct(id) | Type::Enum(id)) = ty else {
        return None;
    };
    TABLE.with(|table| {
        let table = table.borrow();
        let table = table.as_ref()?;
        let position = table.ids.binary_search(&id.0).ok()?;
        Some(table.base + 2 * position as u32 + u32::from(!release))
    })
}

/// Wasm function index of the shared worklist drain function.
pub(super) fn drain_index() -> u32 {
    TABLE.with(|table| {
        let table = table.borrow();
        let table = table.as_ref().expect("installed cleanup table");
        table.base + 2 * table.ids.len() as u32
    })
}

/// Whether the release walk being emitted is a work-mode walk (inside a
/// release function or the drain function).
pub(super) fn work_mode() -> bool {
    WORK.with(Cell::get)
}

/// Defer any container edge reaching a shared cleanup function.
pub(super) fn defers(types: &[TypeDef], element: &Type) -> bool {
    fn mentions(types: &[TypeDef], ids: &[u32], ty: &Type, visiting: &mut HashSet<u32>) -> bool {
        match ty {
            Type::Struct(id) | Type::Enum(id) => {
                if ids.binary_search(&id.0).is_ok() {
                    return true;
                }
                if !visiting.insert(id.0) {
                    return false;
                }
                match types.get(id.0 as usize).map(|definition| &definition.kind) {
                    Some(TypeDefKind::Struct { fields }) => fields
                        .iter()
                        .any(|field| mentions(types, ids, &field.ty, visiting)),
                    Some(TypeDefKind::Enum { variants }) => variants
                        .iter()
                        .flat_map(|variant| &variant.payload)
                        .any(|field| mentions(types, ids, field, visiting)),
                    None => false,
                }
            }
            Type::Array { element, .. } | Type::List(element) | Type::Box(element) => {
                mentions(types, ids, element, visiting)
            }
            _ => false,
        }
    }
    TABLE.with(|table| {
        let table = table.borrow();
        let Some(table) = table.as_ref() else {
            return false;
        };
        mentions(types, &table.ids, element, &mut HashSet::new())
    })
}

/// The worklist head global of the kind (box or List) with element `element`.
pub(super) fn head_global(boxed: bool, element: &Type) -> u32 {
    KINDS.with(|kinds| {
        let mut kinds = kinds.borrow_mut();
        let position = kinds
            .iter()
            .position(|(kind_boxed, kind)| *kind_boxed == boxed && kind == element);
        let position = position.unwrap_or_else(|| {
            kinds.push((boxed, element.clone()));
            kinds.len() - 1
        });
        worklist_head(position)
    })
}

/// Number of worklist head globals the emitted code needs; valid once every
/// release function and the drain function have been emitted.
pub(super) fn head_count() -> u32 {
    KINDS.with(|kinds| kinds.borrow().len() as u32)
}

/// Parameter 0 is the address of the value. Bypass helper dispatch only
/// for the root. Nested shared fields use their own cleanup functions.
pub(super) fn body(
    types: &[TypeDef],
    structs: &[StructLayout],
    id: u32,
    release: bool,
    heap_helpers: Option<crate::string_heap::Helpers>,
) -> Result<WasmFunction, String> {
    let ty = match &types[id as usize].kind {
        TypeDefKind::Struct { .. } => Type::Struct(memobits_ir::TypeId(id)),
        TypeDefKind::Enum { .. } => Type::Enum(memobits_ir::TypeId(id)),
    };
    let depth = max_string_array_depth(types, &ty);
    let local_count = 1 + depth.saturating_mul(2);
    let mut function = WasmFunction::new([(local_count as u32, ValType::I32)]);
    WORK.with(|work| work.set(true));
    let walked = emit_inline_string_storage_cleanup(
        &mut function,
        types,
        structs,
        &ty,
        0,
        0,
        1,
        0,
        heap_helpers,
        release,
    );
    WORK.with(|work| work.set(false));
    walked?;
    function.instruction(&WasmInstruction::End);
    Ok(function)
}

/// The shared drain function: pops deferred items of every kind until all
/// worklists are empty. Emitted last, because walking an item can register
/// further kinds.
pub(super) fn drain(
    types: &[TypeDef],
    structs: &[StructLayout],
    heap_helpers: Option<crate::string_heap::Helpers>,
) -> Result<WasmFunction, String> {
    let releaser = heap_helpers
        .ok_or("missing heap helpers for deferred release")?
        .release;
    // Local 0 is the popped descriptor; nested element walks use the rest.
    // The first pass discovers the kinds (and so the depth); the second emits
    // with the final local count.
    let mut local_count = 8u32;
    for _ in 0..2 {
        let mut function = WasmFunction::new([(local_count, ValType::I32)]);
        WORK.with(|work| work.set(true));
        let emitted = (|| {
            function.instruction(&WasmInstruction::Loop(BlockType::Empty));
            let mut index = 0;
            while let Some((boxed, element)) =
                KINDS.with(|kinds| kinds.borrow().get(index).cloned())
            {
                let head = worklist_head(index);
                function.instruction(&WasmInstruction::GlobalGet(head));
                function.instruction(&WasmInstruction::LocalTee(0));
                function.instruction(&WasmInstruction::If(BlockType::Empty));
                if boxed {
                    // Item: the block. Unlink through its free-list word; its
                    // content sits after the header.
                    function.instruction(&WasmInstruction::LocalGet(0));
                    function.instruction(&WasmInstruction::I32Load(string_heap::header_field(
                        string_heap::NEXT_OFFSET,
                    )));
                    function.instruction(&WasmInstruction::GlobalSet(head));
                    function.instruction(&WasmInstruction::LocalGet(0));
                    function.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                    function.instruction(&WasmInstruction::I32Add);
                    function.instruction(&WasmInstruction::LocalSet(1));
                    emit_string_storage_cleanup(
                        &mut function,
                        types,
                        structs,
                        &element,
                        1,
                        0,
                        2,
                        0,
                        heap_helpers,
                        true,
                    )?;
                    function.instruction(&WasmInstruction::LocalGet(0));
                } else {
                    // Item: the descriptor. Unlink through its data word and
                    // restore it.
                    function.instruction(&WasmInstruction::LocalGet(0));
                    list_descriptor::load_address(&mut function);
                    function.instruction(&WasmInstruction::GlobalSet(head));
                    function.instruction(&WasmInstruction::LocalGet(0));
                    function.instruction(&WasmInstruction::LocalGet(0));
                    list_descriptor::load_allocation(&mut function);
                    function.instruction(&WasmInstruction::I32Const(string_heap::HEADER_BYTES));
                    function.instruction(&WasmInstruction::I32Add);
                    list_descriptor::store_address(&mut function);
                    emit_list_elements_cleanup(
                        &mut function,
                        types,
                        structs,
                        &element,
                        0,
                        0,
                        2,
                        0,
                        heap_helpers,
                    )?;
                    function.instruction(&WasmInstruction::LocalGet(0));
                    list_descriptor::load_allocation(&mut function);
                }
                function.instruction(&WasmInstruction::Call(releaser));
                function.instruction(&WasmInstruction::Br(1));
                function.instruction(&WasmInstruction::End);
                index += 1;
            }
            function.instruction(&WasmInstruction::End);
            function.instruction(&WasmInstruction::End);
            Ok::<(), String>(())
        })();
        WORK.with(|work| work.set(false));
        emitted?;
        let depth = KINDS.with(|kinds| {
            kinds
                .borrow()
                .iter()
                .map(|(_, element)| max_string_array_depth(types, element))
                .max()
                .unwrap_or(0)
        });
        let needed = 8 + (depth as u32 + 2) * 2;
        if needed <= local_count {
            return Ok(function);
        }
        local_count = needed;
    }
    Err("deferred release local count did not settle".into())
}
