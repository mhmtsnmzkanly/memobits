use super::check::function_signature;
use super::liveness::{
    borrow_option_count, is_borrow_option, is_function, is_reference, slot, slot_count, type_at,
};
use super::place::{LoanKey, Place, Root, Step};
use memobits_diagnostics::Span;
use memobits_ir::{
    Access, ArrayInit, Constant, Function, Instruction, InstructionKind, LoanId, Operand, Program,
    Source,
};
use std::collections::{btree_map::Entry, BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Provenance {
    pub(super) roots: BTreeSet<Place>,
    /// Every loan this reference derives from, including its own.
    pub(super) loans: BTreeSet<LoanKey>,
    /// The loans created for this reference itself. A loan that is only an
    /// ancestor of a live reference is an intermediate path step: it stays
    /// reachable for transport checks but does not conflict on its own, since
    /// the live descendants cover exactly the memory still reachable.
    pub(super) own: BTreeSet<LoanKey>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LoanInfo {
    pub(super) roots: BTreeSet<Place>,
    pub(super) parents: BTreeSet<LoanKey>,
    pub(super) access: Access,
    /// Where the loan began: the borrowing instruction, or a parameter's
    /// declaration. Used only to explain conflicts.
    pub(super) origin: Option<Span>,
}

pub(super) fn operand_provenance<'a>(
    function: &Function,
    state: &'a State,
    operand: &Operand,
) -> &'a Provenance {
    static EMPTY: Provenance = Provenance {
        roots: BTreeSet::new(),
        loans: BTreeSet::new(),
        own: BTreeSet::new(),
    };
    slot(operand.source, function)
        .and_then(|slot| state.get(&slot))
        .map(Rc::as_ref)
        .unwrap_or(&EMPTY)
}

pub(super) fn roots_for_owner(function: &Function, state: &State, operand: &Operand) -> Provenance {
    if type_at(function, operand.source).is_some_and(is_reference) {
        let mut provenance = operand_provenance(function, state, operand).clone();
        if provenance.roots.is_empty() {
            provenance.roots.insert(Place::whole(Root::External));
        }
        provenance
    } else {
        let mut provenance = Provenance::default();
        match operand.source {
            Source::Local(local) => {
                provenance.roots.insert(Place::whole(Root::Local(local.0)));
            }
            Source::Value(value) => {
                provenance.roots.insert(Place::whole(Root::Value(value.0)));
            }
            Source::Function(_) => {
                provenance.roots.insert(Place::whole(Root::External));
            }
        }
        provenance
    }
}

/// The locations an address instruction (`Borrow`, `FieldAddr`, `ElementAddr`)
/// may refer to: the owner's locations extended by the instruction's step.
/// External locations carry no path, because two unknown bases cannot be
/// compared field by field.
pub(super) fn address_provenance(
    function: &Function,
    state: &State,
    instruction: &Instruction,
    consts: &[Option<u128>],
) -> Option<(Provenance, Access, LoanId)> {
    let (loan, owner, access, step) = match &instruction.kind {
        InstructionKind::Borrow {
            loan,
            owner,
            access,
        } => (loan, owner, access, None),
        InstructionKind::StringView { loan, source, .. } => {
            return Some((
                roots_for_owner(function, state, source),
                Access::Borrow,
                *loan,
            ));
        }
        InstructionKind::FieldAddr {
            loan,
            base,
            field,
            access,
        } => (loan, base, access, Some(Step::Field(*field))),
        InstructionKind::VariantAddr {
            loan,
            base,
            variant,
            field,
            access,
        } => (loan, base, access, Some(Step::Variant(*variant, *field))),
        InstructionKind::ElementAddr {
            loan,
            base,
            index,
            access,
            ..
        } => {
            let step = match index.source {
                Source::Value(value) => consts
                    .get(value.0 as usize)
                    .copied()
                    .flatten()
                    .map_or(Step::Dynamic, Step::Const),
                _ => Step::Dynamic,
            };
            (loan, base, access, Some(step))
        }
        _ => return None,
    };
    let mut provenance = roots_for_owner(function, state, owner);
    if let Some(step) = step {
        provenance.roots = provenance
            .roots
            .into_iter()
            .map(|mut place| {
                if place.root != Root::External {
                    place.path.push(step);
                }
                place
            })
            .collect();
    }
    Some((provenance, *access, *loan))
}

/// Address values that exist only to be projected further (`g.rows` in
/// `g.rows[0]`): used exactly once, as the base of another address instruction.
/// Their creation is path computation, not an access of their own place; the
/// final address instruction of the chain carries the access and is checked.
pub(super) fn intermediate_addresses(function: &Function) -> HashSet<u32> {
    let mut uses = vec![0u32; function.values.len()];
    let mut as_base = vec![0u32; function.values.len()];
    let mut count = |operand: &Operand, base: bool| {
        if let Source::Value(value) = operand.source {
            if let Some(slot) = uses.get_mut(value.0 as usize) {
                *slot += 1;
            }
            if base {
                if let Some(slot) = as_base.get_mut(value.0 as usize) {
                    *slot += 1;
                }
            }
        }
    };
    for block in &function.blocks {
        for instruction in &block.instructions {
            let base = match &instruction.kind {
                InstructionKind::FieldAddr { base, .. }
                | InstructionKind::VariantAddr { base, .. }
                | InstructionKind::ElementAddr { base, .. } => Some(base),
                _ => None,
            };
            instruction.kind.for_each_operand(|operand| {
                count(
                    operand,
                    base.is_some_and(|base| std::ptr::eq(base, operand)),
                );
            });
        }
        block
            .terminator
            .kind
            .for_each_operand(|operand| count(operand, false));
    }
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter(|instruction| {
            matches!(
                instruction.kind,
                InstructionKind::FieldAddr { .. }
                    | InstructionKind::VariantAddr { .. }
                    | InstructionKind::ElementAddr { .. }
                    | InstructionKind::Borrow { .. }
            )
        })
        .filter_map(|instruction| instruction.output)
        .filter(|output| uses[output.0 as usize] == 1 && as_base[output.0 as usize] == 1)
        .map(|output| output.0)
        .collect()
}

/// Integer constants by value id, so constant indices can be told apart.
pub(super) fn constants(function: &Function) -> Vec<Option<u128>> {
    let mut result = vec![None; function.values.len()];
    for block in &function.blocks {
        for instruction in &block.instructions {
            if let (InstructionKind::Constant(Constant::Integer(text)), Some(output)) =
                (&instruction.kind, instruction.output)
            {
                let text = text.replace('_', "");
                let parsed = match text.strip_prefix("0x") {
                    Some(hex) => u128::from_str_radix(hex, 16).ok(),
                    None => text.parse::<u128>().ok(),
                };
                if let Some(slot) = result.get_mut(output.0 as usize) {
                    *slot = parsed;
                }
            }
        }
    }
    result
}

fn merge_info(infos: &mut HashMap<LoanKey, LoanInfo>, key: LoanKey, info: LoanInfo) {
    if let Some(existing) = infos.get_mut(&key) {
        existing.roots.extend(info.roots);
        existing.parents.extend(info.parents);
    } else {
        infos.insert(key, info);
    }
}

// Omitted slots have three empty sets. Keep the original IR slot numbers so
// liveness, diagnostics and edge arguments all use the same coordinates.
// Sharing is confined to one function check. A growing join detaches its
// own copy before changing any set, including on a loop back edge.
pub(super) type State = BTreeMap<usize, Rc<Provenance>>;

fn join_slot(state: &mut State, slot: usize, incoming: &Rc<Provenance>) -> bool {
    let mut entry = match state.entry(slot) {
        Entry::Vacant(entry) => {
            entry.insert(Rc::clone(incoming));
            return true;
        }
        Entry::Occupied(entry) => entry,
    };
    let target = entry.get_mut();
    if Rc::ptr_eq(target, incoming)
        || (incoming.roots.is_subset(&target.roots)
            && incoming.loans.is_subset(&target.loans)
            && incoming.own.is_subset(&target.own))
    {
        return false;
    }
    let target = Rc::make_mut(target);
    target.roots.extend(incoming.roots.iter().cloned());
    target.loans.extend(incoming.loans.iter().copied());
    target.own.extend(incoming.own.iter().copied());
    true
}

// Every replacement reads the original predecessor, including swaps and
// self-edges. Parameter destinations shadow even a nonempty incoming slot
// when the corresponding argument carries no provenance.
fn join_edge(
    target: &mut State,
    state: &State,
    replacements: &[(usize, Option<usize>)],
    keep: impl Fn(usize) -> bool,
) -> bool {
    let mut changed = false;
    for (&index, value) in state {
        if keep(index)
            && replacements
                .binary_search_by_key(&index, |(i, _)| *i)
                .is_err()
        {
            changed |= join_slot(target, index, value);
        }
    }
    for &(index, source) in replacements {
        if let Some(value) = source.and_then(|i| state.get(&i)) {
            changed |= join_slot(target, index, value);
        }
    }
    changed
}

// Planning reads the entire incoming state but cannot write it. Exchange
// keeps the displaced value so replay can inspect either instruction boundary.
pub(super) enum Update {
    None,
    Replace(usize, Option<Rc<Provenance>>),
    Swap(usize, usize),
    PartialSwap(Box<[Update; 2]>),
}

impl Update {
    fn replace(index: usize, value: Provenance) -> Self {
        let empty = value.roots.is_empty() && value.loans.is_empty() && value.own.is_empty();
        Self::Replace(index, (!empty).then(|| Rc::new(value)))
    }

    pub(super) fn exchange(&mut self, state: &mut State) {
        match self {
            Self::None => {}
            Self::Replace(index, value) => {
                *value = match value.take() {
                    Some(next) => state.insert(*index, next),
                    None => state.remove(index),
                };
            }
            Self::PartialSwap(pair) => {
                for update in pair.iter_mut() {
                    update.exchange(state);
                }
            }
            Self::Swap(left, right) => {
                let a = state.remove(left);
                let b = state.remove(right);
                if let Some(a) = a {
                    state.insert(*right, a);
                }
                if let Some(b) = b {
                    state.insert(*left, b);
                }
            }
        }
    }
}

pub(super) fn transfer_provenance(
    program: &Program,
    function: &Function,
    instruction: &Instruction,
    state: &mut State,
    infos: Option<&mut HashMap<LoanKey, LoanInfo>>,
    consts: &[Option<u128>],
) {
    plan_update(program, function, instruction, state, infos, consts).exchange(state);
}

struct ViewHolder {
    slot: usize,
    partial: bool,
}

fn view_holder(
    program: &Program,
    function: &Function,
    state: &State,
    operand: &Operand,
) -> Option<ViewHolder> {
    let memobits_ir::Type::Reference { inner, .. } = type_at(function, operand.source)? else {
        return None;
    };
    if !is_borrow_option(program, inner) {
        return None;
    }
    let roots = &state.get(&slot(operand.source, function)?)?.roots;
    // The address identifies the container that receives the new view.
    let mut holders = roots.iter().filter_map(|place| {
        let Root::Local(id) = place.root else {
            return None;
        };
        let local = function.locals.get(id as usize)?;
        let fields = borrow_option_count(program, &local.ty);
        (fields > 0).then(|| ViewHolder {
            slot: id as usize,
            partial: (!place.path.is_empty() && fields > 1)
                || place
                    .path
                    .iter()
                    .any(|step| matches!(step, Step::Const(_) | Step::Dynamic)),
        })
    });
    let holder = holders.next()?;
    holders.next().is_none().then_some(holder)
}

// All elements share one provenance slot. A partial write cannot release
// loans held by untouched siblings.
impl ViewHolder {
    fn write(&self, state: &State, source: usize) -> Update {
        let mut value = state.get(&source).cloned();
        if self.partial {
            if let Some(old) = state.get(&self.slot) {
                let merged = Rc::make_mut(value.get_or_insert_with(Default::default));
                merged.roots.extend(old.roots.iter().cloned());
                merged.loans.extend(old.loans.iter().copied());
                merged.own.extend(old.own.iter().copied());
            }
        }
        Update::Replace(self.slot, value)
    }
}

/// A swap writes the two containers, while the borrowed strings follow
/// their contents. Use the same destinations for checking and transfer.
fn view_swap_owners(
    program: &Program,
    function: &Function,
    state: &State,
    left: &Operand,
    right: &Operand,
) -> Option<(ViewHolder, ViewHolder)> {
    let owner = |operand| view_holder(program, function, state, operand);
    Some((owner(left)?, owner(right)?))
}

pub(super) fn plan_update(
    program: &Program,
    function: &Function,
    instruction: &Instruction,
    state: &State,
    infos: Option<&mut HashMap<LoanKey, LoanInfo>>,
    consts: &[Option<u128>],
) -> Update {
    let Some(output) = instruction.output else {
        // Record updates and replace exchange a place with a staging
        // local. Each view loan follows the contents of its container.
        if let InstructionKind::SwapPlaces { left, right } = &instruction.kind {
            if let Some((a, b)) = view_swap_owners(program, function, state, left, right) {
                if a.slot == b.slot {
                    return Update::None;
                }
                if !a.partial && !b.partial {
                    return Update::Swap(a.slot, b.slot);
                }
                // Read both incoming states before changing either destination.
                return Update::PartialSwap(Box::new([
                    a.write(state, b.slot),
                    b.write(state, a.slot),
                ]));
            }
        }
        // Includes indexed assignments, field writes and the loop that
        // fills a nonempty repeated array after zero initialization.
        if let InstructionKind::Store { reference, value } = &instruction.kind {
            if let Some(holder) = view_holder(program, function, state, reference) {
                if let Some(source) = slot(value.source, function) {
                    return holder.write(state, source);
                }
            }
        }
        if let InstructionKind::Assign { target, value, .. } = &instruction.kind {
            let target_index = target.0 as usize;
            let next = slot(value.source, function)
                .and_then(|i| state.get(&i))
                .cloned();
            return Update::Replace(target_index, next);
        }
        return Update::None;
    };
    let output_index = function.locals.len() + output.0 as usize;
    let new = match &instruction.kind {
        InstructionKind::Borrow { .. }
        | InstructionKind::StringView { .. }
        | InstructionKind::ElementAddr { .. }
        | InstructionKind::FieldAddr { .. }
        | InstructionKind::VariantAddr { .. } => {
            let (owner_provenance, access, loan) =
                address_provenance(function, state, instruction, consts)
                    .expect("address instruction");
            let key = LoanKey::Site(loan.0);
            // Only fixed-point propagation collects metadata. Replay reads
            // the converged table and needs just the resulting state.
            if let Some(infos) = infos {
                merge_info(
                    infos,
                    key,
                    LoanInfo {
                        roots: owner_provenance.roots.clone(),
                        parents: owner_provenance.loans.clone(),
                        access,
                        origin: instruction.span,
                    },
                );
            }
            // Borrowing a closure value (to pass it to a `borrow fn`/`share fn`
            // parameter) keeps the closure's own capture loans alive with it.
            // (An owned function value is a wrapper struct that holds the
            // closure's loans, so the owner's own provenance is kept for any
            // owner type: it is empty unless a closure was stored in it.)
            let held = match &instruction.kind {
                InstructionKind::Borrow { owner, .. } => {
                    Some(operand_provenance(function, state, owner))
                }
                // A pattern may keep the projected payload alive after
                // the last use of the aggregate that carries its loans.
                InstructionKind::ElementAddr { base, .. }
                | InstructionKind::FieldAddr { base, .. }
                | InstructionKind::VariantAddr { base, .. }
                    if access == Access::Borrow
                        && type_at(function, base.source)
                            .is_some_and(|ty| is_borrow_option(program, ty)) =>
                {
                    Some(operand_provenance(function, state, base))
                }
                InstructionKind::StringView { source, .. } => {
                    Some(operand_provenance(function, state, source))
                }
                _ => None,
            };
            let mut new = owner_provenance;
            new.loans.insert(key);
            new.own = BTreeSet::from([key]);
            if let Some(held) = held {
                // A writable view container owns loan obligations, but
                // its write address never includes the referents of those
                // loans. A referent may itself be a field of a different
                // view-bearing record, so root type alone cannot tell.
                let writes_views = access == Access::Share
                    && matches!(&instruction.kind, InstructionKind::Borrow { owner, .. }
                        if type_at(function, owner.source).is_some_and(|ty| is_borrow_option(program, ty)));
                if !writes_views {
                    new.roots.extend(held.roots.iter().cloned());
                }
                new.loans.extend(held.loans.iter().copied());
                new.own.extend(held.own.iter().copied());
            }
            new
        }
        InstructionKind::Capture(operand) => operand_provenance(function, state, operand).clone(),
        InstructionKind::Copy { source }
            if is_function(&function.values[output.0 as usize])
                || is_borrow_option(program, &function.values[output.0 as usize]) =>
        {
            operand_provenance(function, state, source).clone()
        }
        // Aggregate values retain all loans carried by their elements.
        InstructionKind::StructNew { fields, .. }
        | InstructionKind::ArrayNew {
            init: ArrayInit::Elements(fields),
        } => {
            let mut held = Provenance::default();
            for field in fields {
                let provenance = operand_provenance(function, state, field);
                held.roots.extend(provenance.roots.iter().cloned());
                held.loans.extend(provenance.loans.iter().copied());
                held.own.extend(provenance.own.iter().copied());
            }
            held
        }
        // A closure holds the loans of everything it captures.
        InstructionKind::ClosureNew { captures, .. } => {
            let mut held = Provenance::default();
            for capture in captures {
                let provenance = operand_provenance(function, state, capture);
                held.roots.extend(provenance.roots.iter().cloned());
                held.loans.extend(provenance.loans.iter().copied());
                held.own.extend(provenance.own.iter().copied());
            }
            held
        }
        // Borrowed Option payloads carry the source loan through nested
        // Option chains and aggregates that contain these payloads.
        InstructionKind::EnumNew { payload, .. } => {
            let mut held = Provenance::default();
            for operand in payload {
                if type_at(function, operand.source)
                    .is_some_and(|ty| is_reference(ty) || is_borrow_option(program, ty))
                {
                    let provenance = operand_provenance(function, state, operand);
                    held.roots.extend(provenance.roots.iter().cloned());
                    held.loans.extend(provenance.loans.iter().copied());
                    held.own.extend(provenance.own.iter().copied());
                }
            }
            held
        }
        InstructionKind::VariantExtract { base, .. }
            if is_reference(&function.values[output.0 as usize])
                || is_borrow_option(program, &function.values[output.0 as usize]) =>
        {
            operand_provenance(function, state, base).clone()
        }
        InstructionKind::Load { reference }
            if is_reference(&function.values[output.0 as usize])
                || is_borrow_option(program, &function.values[output.0 as usize]) =>
        {
            operand_provenance(function, state, reference).clone()
        }
        InstructionKind::Call { .. } if is_reference(&function.values[output.0 as usize]) => {
            Provenance {
                roots: BTreeSet::from([Place::whole(Root::External)]),
                loans: BTreeSet::new(),
                own: BTreeSet::new(),
            }
        }
        InstructionKind::Call { callee, arguments }
            if is_borrow_option(program, &function.values[output.0 as usize]) =>
        {
            function_signature(program, function, callee)
                .and_then(|signature| {
                    signature
                        .borrowed_result_source
                        .and_then(|source| arguments.get(source))
                })
                .map_or_else(Provenance::default, |source| {
                    operand_provenance(function, state, source).clone()
                })
        }
        _ => Provenance::default(),
    };
    if output_index < slot_count(function) {
        Update::replace(output_index, new)
    } else {
        Update::None
    }
}

pub(super) fn provenance(
    program: &Program,
    function: &Function,
    reachable: &[bool],
    consts: &[Option<u128>],
    live: Option<&super::liveness::Liveness>,
) -> (Vec<State>, HashMap<LoanKey, LoanInfo>) {
    let mut inputs = vec![State::new(); function.blocks.len()];
    let mut infos = HashMap::new();
    for (local, parameter) in function
        .parameter_locals
        .iter()
        .zip(&function.signature.parameters)
    {
        if parameter.access != Access::Owned {
            let key = LoanKey::Parameter(local.0);
            let info = LoanInfo {
                roots: BTreeSet::from([Place::whole(Root::Parameter(local.0))]),
                parents: BTreeSet::new(),
                access: parameter.access,
                origin: Some(function.locals[local.0 as usize].span),
            };
            merge_info(&mut infos, key, info);
            inputs[function.entry.0 as usize].insert(
                local.0 as usize,
                Rc::new(Provenance {
                    roots: BTreeSet::from([Place::whole(Root::Parameter(local.0))]),
                    loans: BTreeSet::from([key]),
                    own: BTreeSet::from([key]),
                }),
            );
        }
    }

    // A block is processed only once some edge has delivered a state to it.
    // Otherwise its loans would be recorded with empty owner provenance (an
    // `External` root) and that spurious root would stay in `infos` forever.
    let mut delivered = vec![false; function.blocks.len()];
    delivered[function.entry.0 as usize] = true;
    // Keep the original forward sweep order. Transfer writes loan metadata
    // but never reads it, so an unchanged input cannot add new facts.
    let mut pending = delivered.clone();
    while pending.contains(&true) {
        #[cfg(test)]
        super::metrics::record(|m| m.convergence_rounds += 1);
        for (block_index, block) in function.blocks.iter().enumerate() {
            if !std::mem::take(&mut pending[block_index]) || !reachable[block_index] {
                continue;
            }
            #[cfg(test)]
            super::metrics::record(|m| m.cloned_state_entries += inputs[block_index].len());
            let mut state = inputs[block_index].clone();
            for instruction in &block.instructions {
                transfer_provenance(
                    program,
                    function,
                    instruction,
                    &mut state,
                    Some(&mut infos),
                    consts,
                );
            }
            for edge in block.terminator.kind.edges() {
                let Some(target) = function.blocks.get(edge.target.0 as usize) else {
                    continue;
                };
                // Edge arguments are read simultaneously from the predecessor
                // state, even when an argument names a target parameter.
                let mut replacements: Vec<_> = edge
                    .arguments
                    .iter()
                    .zip(&target.parameters)
                    .map(|(argument, parameter)| {
                        let ty = &function.values[parameter.0 as usize];
                        let source =
                            if is_reference(ty) || is_function(ty) || is_borrow_option(program, ty)
                            {
                                slot(argument.source, function)
                            } else {
                                None
                            };
                        (function.locals.len() + parameter.0 as usize, source)
                    })
                    .collect();
                replacements.sort_unstable_by_key(|(index, _)| *index);
                let index = edge.target.0 as usize;
                // Only omit SSA facts dead at this specific successor entry.
                // Locals can be read indirectly through a view holder. Keep
                // them all. Edge replacements always read the full predecessor,
                // including simultaneous swaps and loop-carried arguments.
                let grew = join_edge(&mut inputs[index], &state, &replacements, |slot| {
                    slot < function.locals.len() || live.is_none_or(|l| l.entries[index][slot])
                });
                pending[index] |= !delivered[index] || grew;
                delivered[index] = true;
            }
        }
    }
    (inputs, infos)
}

// Loan metadata is immutable after convergence. Only membership and
// directness vary between instruction boundaries. Keep identity order so
// conflict reporting can stop at the first overlapping loan.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct ActiveLoan<'a> {
    pub(super) info: &'a LoanInfo,
    pub(super) direct: bool,
}

pub(super) type ActiveLoans<'a> = BTreeMap<LoanKey, ActiveLoan<'a>>;

pub(super) fn active_loans<'a>(
    state: &State,
    live: &[bool],
    infos: &'a HashMap<LoanKey, LoanInfo>,
) -> ActiveLoans<'a> {
    #[cfg(test)]
    super::metrics::record(|m| m.active_scan_slots += state.len());
    let mut active = ActiveLoans::new();
    let mut pending = Vec::new();
    for (&index, provenance) in state {
        if live.get(index).copied().unwrap_or(false) {
            for &key in &provenance.loans {
                let Some(info) = infos.get(&key) else {
                    continue;
                };
                let loan = active.entry(key).or_insert_with(|| {
                    pending.extend(info.parents.iter().copied());
                    ActiveLoan {
                        info,
                        direct: false,
                    }
                });
                loan.direct |= provenance.own.contains(&key);
            }
        }
    }
    while let Some(key) = pending.pop() {
        if let Entry::Vacant(entry) = active.entry(key) {
            if let Some(info) = infos.get(&key) {
                pending.extend(info.parents.iter().copied());
                entry.insert(ActiveLoan {
                    info,
                    direct: false,
                });
            }
        }
    }
    active
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_diagnostics::{SourceId, Span};
    use memobits_ir::*;

    #[test]
    fn active_loans_share_metadata_and_order_direct_conflicts_by_identity() {
        let first = LoanKey::Site(1);
        let last = LoanKey::Site(8);
        let ancestor = LoanKey::Parameter(2);
        let info = |parents| LoanInfo {
            roots: BTreeSet::from([Place::whole(Root::Local(0))]),
            parents,
            access: Access::Borrow,
            origin: None,
        };
        let infos = HashMap::from([
            (last, info(BTreeSet::from([ancestor]))),
            (ancestor, info(BTreeSet::new())),
            (first, info(BTreeSet::new())),
        ]);
        let slot = |key| {
            Rc::new(Provenance {
                loans: BTreeSet::from([key]),
                own: BTreeSet::from([key]),
                ..Default::default()
            })
        };
        let state = State::from([(0, slot(last)), (1, slot(first)), (2, slot(ancestor))]);
        let active = active_loans(&state, &[true, true, false], &infos);
        assert_eq!(
            active.keys().copied().collect::<Vec<_>>(),
            [first, last, ancestor]
        );
        assert!(active[&first].direct && active[&last].direct);
        assert!(!active[&ancestor].direct);
        assert!(std::ptr::eq(active[&last].info, &infos[&last]));
        assert!(active_loans(&state, &[true; 3], &infos)[&ancestor].direct);
        assert!(active_loans(&state, &[false; 3], &infos).is_empty());
    }

    #[test]
    fn reversible_updates_match_cloned_instruction_boundaries() {
        let owner = |id| Provenance {
            roots: BTreeSet::from([Place::whole(Root::Local(id))]),
            loans: BTreeSet::from([LoanKey::Parameter(id), LoanKey::Site(id)]),
            own: BTreeSet::from([LoanKey::Site(id)]),
        };

        let mut expected = [owner(0), owner(1), Provenance::default()];
        let mut state = State::from([(0, Rc::new(owner(0))), (1, Rc::new(owner(1)))]);
        for mut update in [
            Update::replace(2, owner(2)),
            Update::Swap(0, 2),
            Update::None,
            Update::replace(1, Provenance::default()),
            Update::Swap(2, 2),
            Update::PartialSwap(Box::new([
                Update::replace(1, owner(7)),
                Update::replace(2, owner(8)),
            ])),
            Update::Swap(1, 2),
            Update::Swap(2, 0),
            Update::replace(0, owner(3)),
        ] {
            let before = state.clone();
            match &update {
                Update::None => {}
                Update::Replace(index, value) => {
                    expected[*index] = value.as_deref().cloned().unwrap_or_default()
                }
                Update::Swap(a, b) => expected.swap(*a, *b),
                Update::PartialSwap(_) => {
                    expected[1] = owner(7);
                    expected[2] = owner(8);
                }
            }
            update.exchange(&mut state);
            let after = state.clone();
            for (i, value) in expected.iter().enumerate() {
                assert_eq!(
                    state.get(&i).map(Rc::as_ref),
                    (value != &Provenance::default()).then_some(value)
                );
            }
            update.exchange(&mut state);
            assert_eq!(state, before);
            update.exchange(&mut state);
            assert_eq!(state, after);
        }
    }

    #[test]
    fn joins_report_each_independent_set_change_without_mutating_predecessors() {
        let mut state = State::new();
        let mut incoming = Provenance::default();
        incoming.roots.insert(Place::whole(Root::Local(1)));
        let source = Rc::new(incoming.clone());
        assert!(join_slot(&mut state, 10000, &source));
        assert!(Rc::ptr_eq(&state[&10000], &source));
        assert!(!join_slot(&mut state, 10000, &source));

        incoming.roots.clear();
        incoming.loans.insert(LoanKey::Site(2));
        assert!(join_slot(&mut state, 10000, &Rc::new(incoming.clone())));
        assert!(source.loans.is_empty());
        assert!(!join_slot(&mut state, 10000, &source));
        incoming.loans.clear();
        incoming.own.insert(LoanKey::Site(2));
        assert!(join_slot(&mut state, 10000, &Rc::new(incoming.clone())));
        assert!(!join_slot(&mut state, 10000, &Rc::new(incoming.clone())));
        incoming.roots.insert(Place::whole(Root::Local(1)));
        incoming.loans.insert(LoanKey::Site(2));
        assert_eq!(*state[&10000], incoming);
        assert_eq!(state.len(), 1);
    }

    #[test]
    fn parallel_edge_arguments_match_dense_slot_union() {
        // Every occupancy mask, including empty argument slots and slots
        // that must be shadowed. Accumulate on top of a previous edge.
        for mask in 0..32 {
            let mut input = State::new();
            let mut dense = [0u8; 5];
            for (i, bits) in dense.iter_mut().enumerate() {
                if mask & (1 << i) != 0 {
                    *bits = 1 << i;
                    input.insert(
                        i,
                        Rc::new(Provenance {
                            loans: BTreeSet::from([LoanKey::Site(i as u32)]),
                            ..Provenance::default()
                        }),
                    );
                }
            }
            let mut target = State::new();
            let mut expected = [0u8; 5];
            for source in [Some(3), Some(0), None, Some(4)] {
                let args = [(0, source), (1, None), (3, Some(0)), (4, Some(0))];
                let mut edge = dense;
                for (i, from) in args {
                    edge[i] = from.map(|i| dense[i]).unwrap_or_default();
                }
                let before = expected;
                for (slot, next) in expected.iter_mut().zip(edge) {
                    *slot |= next;
                }
                assert_eq!(
                    join_edge(&mut target, &input, &args, |_| true),
                    before != expected
                );
                assert!(!join_edge(&mut target, &input, &args, |_| true));
                for (i, bits) in expected.iter().enumerate() {
                    let loans: BTreeSet<_> = (0..5)
                        .filter(|j| bits & (1 << j) != 0)
                        .map(LoanKey::Site)
                        .collect();
                    assert_eq!(
                        target.get(&i).map(|p| &p.loans),
                        (!loans.is_empty()).then_some(&loans)
                    );
                }
            }
        }
    }

    #[test]
    fn self_edge_arguments_use_the_same_predecessor_state() {
        let span = Span {
            source: SourceId(0),
            start: 0,
            end: 1,
        };
        let ty = Type::Primitive(Primitive::I32);
        let reference = Type::Reference {
            access: Access::Borrow,
            inner: Box::new(ty.clone()),
        };
        let operand = |source, mode| Operand {
            source,
            mode,
            span: Some(span),
        };
        let function = Function {
            path: CanonicalFunction {
                package: "test".into(),
                module: vec!["main".into()],
                name: "swap".into(),
            },
            span,
            signature: Signature {
                parameters: vec![
                    ParameterType {
                        access: Access::Owned,
                        ty: ty.clone(),
                    },
                    ParameterType {
                        access: Access::Owned,
                        ty: ty.clone(),
                    },
                ],
                result: Box::new(Type::Primitive(Primitive::Unit)),
                borrowed_result_source: None,
            },
            parameter_locals: vec![LocalId(0), LocalId(1)],
            locals: ["a", "b"]
                .into_iter()
                .map(|name| Local {
                    name: name.into(),
                    ty: ty.clone(),
                    mutable: false,
                    kind: LocalKind::Ordinary,
                    span,
                })
                .collect(),
            values: vec![reference; 4],
            blocks: vec![
                Block {
                    parameters: vec![],
                    instructions: (0..2)
                        .map(|i| Instruction {
                            span: Some(span),
                            output: Some(ValueId(i)),
                            kind: InstructionKind::Borrow {
                                loan: LoanId(i),
                                owner: operand(Source::Local(LocalId(i)), UseMode::Borrow),
                                access: Access::Borrow,
                            },
                        })
                        .collect(),
                    terminator: Terminator {
                        span: Some(span),
                        kind: TerminatorKind::Goto(Edge {
                            target: BlockId(1),
                            arguments: (0..2)
                                .map(|i| operand(Source::Value(ValueId(i)), UseMode::Consume))
                                .collect(),
                        }),
                    },
                },
                Block {
                    parameters: vec![ValueId(3), ValueId(2)],
                    instructions: vec![],
                    terminator: Terminator {
                        span: Some(span),
                        kind: TerminatorKind::Goto(Edge {
                            target: BlockId(1),
                            arguments: [2, 3]
                                .into_iter()
                                .map(|i| operand(Source::Value(ValueId(i)), UseMode::Consume))
                                .collect(),
                        }),
                    },
                },
            ],
            entry: BlockId(0),
        };
        let reachable = super::super::liveness::reachable(&function);
        let program = Program::default();
        let consts = constants(&function);
        let (inputs, infos) = provenance(&program, &function, &reachable, &consts, None);
        let mut state = inputs[0].clone();
        for (index, instruction) in function.blocks[0].instructions.iter().enumerate() {
            // Each borrow creates one independent loan rooted at its owner.
            let before = state.clone();
            let mut expected = before.clone();
            let key = LoanKey::Site(index as u32);
            let info = &infos[&key];
            assert_eq!(
                info.roots,
                BTreeSet::from([Place::whole(Root::Local(index as u32))])
            );
            assert!(info.parents.is_empty());
            assert_eq!(info.access, Access::Borrow);
            assert_eq!(info.origin, instruction.span);
            expected.insert(
                function.locals.len() + index,
                Rc::new(Provenance {
                    roots: BTreeSet::from([Place::whole(Root::Local(index as u32))]),
                    loans: BTreeSet::from([key]),
                    own: BTreeSet::from([key]),
                }),
            );
            let mut update = plan_update(&program, &function, instruction, &state, None, &consts);
            update.exchange(&mut state);
            let live = vec![true; slot_count(&function)];
            assert_eq!(
                active_loans(&state, &live, &infos),
                active_loans(&expected, &live, &infos)
            );
            update.exchange(&mut state);
            assert_eq!(state, before);
            update.exchange(&mut state);
            assert_eq!(state, expected);
        }
        let expected = BTreeSet::from([Place::whole(Root::Local(0)), Place::whole(Root::Local(1))]);
        // The entry supplies distinct roots. The self-edge swaps them, so
        // both parameters acquire both roots at the fixed point.
        assert_eq!(inputs[1][&4].roots, expected);
        assert_eq!(inputs[1][&5].roots, expected);

        let live = super::super::liveness::liveness(&function, &reachable);
        let boundaries = super::super::liveness::block_liveness(&function, &live, 1);
        assert_eq!(boundaries.len(), 1);
        assert!(boundaries[0][4] && boundaries[0][5]);

        // Dense propagation is the oracle. Only the two dead SSA source
        // facts may disappear. The simultaneous, swapped arguments and
        // metadata must agree even after the loop reaches its fixed point.
        let (sparse, loans) = provenance(&program, &function, &reachable, &consts, Some(&live));
        assert_eq!(loans, infos);
        assert_eq!(sparse[1].len(), 2);
        assert!(inputs[1].len() > sparse[1].len());
        for slot in [4, 5] {
            assert_eq!(sparse[1][&slot], inputs[1][&slot]);
        }
        assert_eq!(
            active_loans(&inputs[1], &boundaries[0], &infos),
            active_loans(&sparse[1], &boundaries[0], &loans)
        );

        let mut rows = super::super::liveness::Boundaries::default();
        for index in [0, 1, 0] {
            let fresh = super::super::liveness::block_liveness(&function, &live, index);
            assert_eq!(rows.start(&function, &live, index), fresh[0]);
            for expected in &fresh[1..] {
                assert_eq!(rows.advance(), expected);
            }
        }

        // A source read by a successor remains live even if it is not
        // passed as a block argument.
        let mut extended = function.clone();
        extended.blocks[1].terminator.kind =
            TerminatorKind::Return(Some(operand(Source::Value(ValueId(0)), UseMode::Consume)));
        let extended_live = super::super::liveness::liveness(&extended, &reachable);
        let (extended_inputs, _) = provenance(
            &program,
            &extended,
            &reachable,
            &consts,
            Some(&extended_live),
        );
        assert!(extended_inputs[1].contains_key(&2));
        assert!(!extended_inputs[1].contains_key(&3));

        // Empty input is still a first delivery, including on backward
        // edges to blocks which create their own loans.
        let mut with_prefix = function;
        for target in [0, 2] {
            with_prefix.blocks.push(Block {
                parameters: vec![],
                instructions: vec![],
                terminator: Terminator {
                    span: Some(span),
                    kind: TerminatorKind::Goto(Edge {
                        target: BlockId(target),
                        arguments: vec![],
                    }),
                },
            });
        }
        with_prefix.entry = BlockId(3);
        let reachable = super::super::liveness::reachable(&with_prefix);
        let (prefixed, metadata) = provenance(&program, &with_prefix, &reachable, &consts, None);
        assert_eq!(metadata, infos);
        assert_eq!(prefixed[..2], inputs);
    }
}
