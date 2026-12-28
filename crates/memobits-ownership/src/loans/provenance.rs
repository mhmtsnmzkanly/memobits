use super::check::function_signature;
use super::liveness::{is_borrow_option, is_function, is_reference, slot, slot_count, type_at};
use super::place::{LoanKey, Place, Root, Step};
use memobits_diagnostics::Span;
use memobits_ir::{
    Access, Constant, Function, Instruction, InstructionKind, LoanId, Operand, Program, Source,
};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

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
    /// Only set on entries of the active set: a live reference holds this loan
    /// itself rather than through a descendant.
    pub(super) direct: bool,
    /// Where the loan began: the borrowing instruction, or a parameter's
    /// declaration. Used only to explain conflicts.
    pub(super) origin: Option<Span>,
}

pub(super) fn operand_provenance(
    function: &Function,
    state: &[Provenance],
    operand: &Operand,
) -> Provenance {
    slot(operand.source, function)
        .and_then(|slot| state.get(slot))
        .cloned()
        .unwrap_or_default()
}

pub(super) fn roots_for_owner(
    function: &Function,
    state: &[Provenance],
    operand: &Operand,
) -> Provenance {
    if type_at(function, operand.source).is_some_and(is_reference) {
        let mut provenance = operand_provenance(function, state, operand);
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
    state: &[Provenance],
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

fn merge_info(infos: &mut HashMap<LoanKey, LoanInfo>, key: LoanKey, info: LoanInfo) -> bool {
    if let Some(existing) = infos.get_mut(&key) {
        let roots_changed = existing.roots.len() != existing.roots.union(&info.roots).count();
        let parents_changed =
            existing.parents.len() != existing.parents.union(&info.parents).count();
        existing.roots.extend(info.roots);
        existing.parents.extend(info.parents);
        roots_changed || parents_changed
    } else {
        infos.insert(key, info);
        true
    }
}

fn join_provenance(target: &mut Provenance, incoming: &Provenance) -> bool {
    // Most scalar slots have no provenance. Avoid constructing three tree
    // iterators for every such slot on every control-flow edge.
    if incoming.roots.is_empty() && incoming.loans.is_empty() && incoming.own.is_empty() {
        return false;
    }
    // Joins only add members. An unchanged length therefore means the
    // corresponding set is unchanged.
    let lengths = (target.roots.len(), target.loans.len(), target.own.len());
    target.roots.extend(incoming.roots.iter().cloned());
    target.loans.extend(incoming.loans.iter().copied());
    target.own.extend(incoming.own.iter().copied());
    lengths != (target.roots.len(), target.loans.len(), target.own.len())
}

// Planning reads the entire incoming state but cannot write it. Exchange
// keeps the displaced value so replay can inspect either instruction boundary.
pub(super) enum Update {
    None,
    Replace(usize, Provenance),
    Swap(usize, usize),
}

impl Update {
    pub(super) fn exchange(&mut self, state: &mut [Provenance]) {
        match self {
            Self::None => {}
            Self::Replace(index, value) => std::mem::swap(&mut state[*index], value),
            Self::Swap(left, right) => state.swap(*left, *right),
        }
    }
}

pub(super) fn transfer_provenance(
    program: &Program,
    function: &Function,
    instruction: &Instruction,
    state: &mut [Provenance],
    infos: Option<&mut HashMap<LoanKey, LoanInfo>>,
    consts: &[Option<u128>],
) {
    plan_update(program, function, instruction, state, infos, consts).exchange(state);
}

pub(super) fn plan_update(
    program: &Program,
    function: &Function,
    instruction: &Instruction,
    state: &[Provenance],
    infos: Option<&mut HashMap<LoanKey, LoanInfo>>,
    consts: &[Option<u128>],
) -> Update {
    let Some(output) = instruction.output else {
        // A record update exchanges a field with a staging local. If the
        // field carries the record's one borrowed Option, its source loan
        // follows the contents, not the addresses used for the exchange.
        if let InstructionKind::SwapPlaces { left, right } = &instruction.kind {
            let owner = |operand: &Operand| {
                let memobits_ir::Type::Reference { inner, .. } = type_at(function, operand.source)?
                else {
                    return None;
                };
                if !is_borrow_option(program, inner) {
                    return None;
                }
                let roots = &state.get(slot(operand.source, function)?)?.roots;
                // Borrow also carries the underlying string's roots.
                // Only the container itself is a destination of the swap.
                let mut holders = roots.iter().filter_map(|place| {
                    let Root::Local(id) = place.root else {
                        return None;
                    };
                    let local = function.locals.get(id as usize)?;
                    is_borrow_option(program, &local.ty).then_some(id as usize)
                });
                let holder = holders.next()?;
                holders.next().is_none().then_some(holder)
            };
            if let (Some(a), Some(b)) = (owner(left), owner(right)) {
                return Update::Swap(a, b);
            }
        }
        if let InstructionKind::Assign { target, value, .. } = &instruction.kind {
            let target_index = target.0 as usize;
            let new = operand_provenance(function, state, value);
            return Update::Replace(target_index, new);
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
                        direct: false,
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
                InstructionKind::StringView { source, .. } => {
                    Some(operand_provenance(function, state, source))
                }
                _ => None,
            };
            let mut new = owner_provenance;
            new.loans.insert(key);
            new.own = BTreeSet::from([key]);
            if let Some(held) = held {
                new.roots.extend(held.roots);
                new.loans.extend(held.loans);
                new.own.extend(held.own);
            }
            new
        }
        InstructionKind::Capture(operand) => operand_provenance(function, state, operand),
        InstructionKind::Copy { source } if is_function(&function.values[output.0 as usize]) => {
            operand_provenance(function, state, source)
        }
        // A wrapper struct holds the loans of the second-class closure in it.
        InstructionKind::StructNew { fields, .. } => {
            let mut held = Provenance::default();
            for field in fields {
                let provenance = operand_provenance(function, state, field);
                held.roots.extend(provenance.roots);
                held.loans.extend(provenance.loans);
                held.own.extend(provenance.own);
            }
            held
        }
        // A closure holds the loans of everything it captures.
        InstructionKind::ClosureNew { captures, .. } => {
            let mut held = Provenance::default();
            for capture in captures {
                let provenance = operand_provenance(function, state, capture);
                held.roots.extend(provenance.roots);
                held.loans.extend(provenance.loans);
                held.own.extend(provenance.own);
            }
            held
        }
        // Borrowed Option payloads carry the source loan through nested
        // Option chains and records that contain one such payload.
        InstructionKind::EnumNew { payload, .. } => {
            let mut held = Provenance::default();
            for operand in payload {
                if type_at(function, operand.source)
                    .is_some_and(|ty| is_reference(ty) || is_borrow_option(program, ty))
                {
                    let provenance = operand_provenance(function, state, operand);
                    held.roots.extend(provenance.roots);
                    held.loans.extend(provenance.loans);
                    held.own.extend(provenance.own);
                }
            }
            held
        }
        InstructionKind::VariantExtract { base, .. }
            if is_reference(&function.values[output.0 as usize]) =>
        {
            operand_provenance(function, state, base)
        }
        InstructionKind::Load { reference }
            if is_reference(&function.values[output.0 as usize]) =>
        {
            operand_provenance(function, state, reference)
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
                    operand_provenance(function, state, source)
                })
        }
        _ => Provenance::default(),
    };
    if output_index < state.len() {
        Update::Replace(output_index, new)
    } else {
        Update::None
    }
}

pub(super) fn provenance(
    program: &Program,
    function: &Function,
    reachable: &[bool],
) -> (Vec<Vec<Provenance>>, HashMap<LoanKey, LoanInfo>) {
    let slots = slot_count(function);
    let consts = constants(function);
    let mut inputs = vec![vec![Provenance::default(); slots]; function.blocks.len()];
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
                direct: false,
                origin: Some(function.locals[local.0 as usize].span),
            };
            merge_info(&mut infos, key, info);
            inputs[function.entry.0 as usize][local.0 as usize] = Provenance {
                roots: BTreeSet::from([Place::whole(Root::Parameter(local.0))]),
                loans: BTreeSet::from([key]),
                own: BTreeSet::from([key]),
            };
        }
    }

    // A block is processed only once some edge has delivered a state to it.
    // Otherwise its loans would be recorded with empty owner provenance (an
    // `External` root) and that spurious root would stay in `infos` forever.
    let mut delivered = vec![false; function.blocks.len()];
    delivered[function.entry.0 as usize] = true;
    loop {
        #[cfg(test)]
        super::metrics::record(|m| m.convergence_rounds += 1);
        let mut changed = false;
        let previous_infos = infos.clone();
        for (block_index, block) in function.blocks.iter().enumerate() {
            if !reachable[block_index] || !delivered[block_index] {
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
                    &consts,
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
                let mut replacements = replacements.into_iter().peekable();
                let empty = Provenance::default();
                let target_index = edge.target.0 as usize;
                changed |= !delivered[target_index];
                delivered[target_index] = true;
                let target_state = &mut inputs[edge.target.0 as usize];
                for (index, (target, incoming)) in target_state.iter_mut().zip(&state).enumerate() {
                    let incoming = if replacements.peek().is_some_and(|(slot, _)| *slot == index) {
                        let (_, source) = replacements.next().expect("peeked replacement");
                        source.and_then(|slot| state.get(slot)).unwrap_or(&empty)
                    } else {
                        incoming
                    };
                    changed |= join_provenance(target, incoming);
                }
            }
        }
        if !changed && infos == previous_infos {
            break;
        }
    }
    (inputs, infos)
}

pub(super) fn active_loans(
    state: &[Provenance],
    live: &[bool],
    infos: &HashMap<LoanKey, LoanInfo>,
) -> HashMap<LoanKey, LoanInfo> {
    #[cfg(test)]
    super::metrics::record(|m| m.active_scan_slots += state.len());
    let mut active = HashMap::new();
    let mut queue = VecDeque::new();
    let mut direct = BTreeSet::new();
    for (index, provenance) in state.iter().enumerate() {
        if live.get(index).copied().unwrap_or(false) {
            queue.extend(provenance.loans.iter().copied());
            direct.extend(provenance.own.iter().copied());
        }
    }
    while let Some(key) = queue.pop_front() {
        if active.contains_key(&key) {
            continue;
        }
        if let Some(info) = infos.get(&key) {
            queue.extend(info.parents.iter().copied());
            let mut info = info.clone();
            info.direct = direct.contains(&key);
            active.insert(key, info);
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
    fn reversible_updates_match_cloned_instruction_boundaries() {
        let owner = |id| Provenance {
            roots: BTreeSet::from([Place::whole(Root::Local(id))]),
            loans: BTreeSet::from([LoanKey::Parameter(id), LoanKey::Site(id)]),
            own: BTreeSet::from([LoanKey::Site(id)]),
        };
        let mut state = vec![owner(0), owner(1), Provenance::default()];
        for mut update in [
            Update::Replace(2, owner(2)),
            Update::Swap(0, 2),
            Update::None,
            Update::Replace(1, Provenance::default()),
            Update::Swap(2, 2),
            Update::Replace(0, owner(3)),
        ] {
            let before = state.clone();
            let mut expected = before.clone();
            match &update {
                Update::None => {}
                Update::Replace(index, value) => expected[*index] = value.clone(),
                Update::Swap(a, b) => {
                    expected[*a] = before[*b].clone();
                    expected[*b] = before[*a].clone();
                }
            }
            update.exchange(&mut state);
            assert_eq!(state, expected);
            update.exchange(&mut state);
            assert_eq!(state, before);
            update.exchange(&mut state);
            assert_eq!(state, expected);
        }
    }

    #[test]
    fn joins_report_each_independent_set_change() {
        let mut target = Provenance::default();
        let mut incoming = Provenance::default();
        incoming.roots.insert(Place::whole(Root::Local(1)));
        assert!(join_provenance(&mut target, &incoming));
        assert!(!join_provenance(&mut target, &incoming));

        incoming.roots.clear();
        incoming.loans.insert(LoanKey::Site(2));
        assert!(join_provenance(&mut target, &incoming));
        incoming.loans.clear();
        incoming.own.insert(LoanKey::Site(2));
        assert!(join_provenance(&mut target, &incoming));
        assert!(!join_provenance(&mut target, &incoming));
        incoming.roots.insert(Place::whole(Root::Local(1)));
        incoming.loans.insert(LoanKey::Site(2));
        assert_eq!(target, incoming);
        assert!(!join_provenance(&mut target, &Provenance::default()));
        assert_eq!(target, incoming);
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
        let (inputs, infos) = provenance(&program, &function, &reachable);
        let mut state = inputs[0].clone();
        let consts = constants(&function);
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
            assert!(!info.direct);
            expected[function.locals.len() + index] = Provenance {
                roots: BTreeSet::from([Place::whole(Root::Local(index as u32))]),
                loans: BTreeSet::from([key]),
                own: BTreeSet::from([key]),
            };
            let mut update = plan_update(&program, &function, instruction, &state, None, &consts);
            update.exchange(&mut state);
            let live = vec![true; state.len()];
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
        assert_eq!(inputs[1][4].roots, expected);
        assert_eq!(inputs[1][5].roots, expected);

        let live = super::super::liveness::liveness(&function, &reachable);
        let boundaries = super::super::liveness::block_liveness(&function, &live, 1);
        assert_eq!(boundaries.len(), 1);
        assert!(boundaries[0][4] && boundaries[0][5]);
    }
}
