use super::diagnostics::{
    access_verb, address_action, conflict_diagnostic, diagnostic, feeds_swap, index_help,
    loan_state, place_name, Conflict, Pending,
};
use super::liveness::{is_borrow_option, is_reference, type_at};
use super::place::{places_may_overlap, LoanKey, Place, Root, Step};
use super::provenance::{
    active_loans, address_provenance, operand_provenance, roots_for_owner, ActiveLoans, LoanInfo,
    Provenance, State,
};
use memobits_diagnostics::{Label, Span};
use memobits_ir::{
    Access, Block, Function, Instruction, InstructionKind, Operand, Program, Source,
    TerminatorKind, Type, UseMode, ValueId,
};
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

pub(super) fn check_terminator(
    program: &Program,
    function: &Function,
    block: &Block,
    state: &State,
    live: &[bool],
    infos: &HashMap<LoanKey, LoanInfo>,
    diagnostics: &mut Vec<Pending>,
) {
    let active = active_loans(state, live, infos);
    if let (Some(source_index), TerminatorKind::Return(Some(value))) = (
        function.signature.borrowed_result_source,
        &block.terminator.kind,
    ) {
        if type_at(function, value.source).is_some_and(|ty| is_borrow_option(program, ty)) {
            let expected = function
                .parameter_locals
                .get(source_index)
                .map(|local| Place::whole(Root::Parameter(local.0)));
            let provenance = operand_provenance(function, state, value);
            let Some(expected) = expected else {
                diagnostics.push(diagnostic(
                    6,
                    value.span.or(block.terminator.span),
                    "borrowed result source parameter is unavailable",
                ));
                return;
            };
            // `External` is the conservative fallback used while CFG
            // provenance is still converging. It can be accumulated before a
            // predecessor supplies the concrete parameter root, so compare
            // the concrete roots here and leave the conservative root intact
            // for ordinary alias checks.
            let concrete_roots = provenance
                .roots
                .iter()
                .filter(|place| place.root != Root::External)
                .collect::<Vec<_>>();
            let has_unknown_root = provenance
                .roots
                .iter()
                .any(|place| place.root == Root::External);
            let invalid_source = if concrete_roots.is_empty() {
                has_unknown_root
            } else {
                concrete_roots.len() != 1 || !concrete_roots.contains(&&expected)
            };
            if invalid_source {
                diagnostics.push(diagnostic(
                    6,
                    value.span.or(block.terminator.span),
                    "returned String view does not originate from the declared `from` parameter",
                ));
            }
        }
    }
    block.terminator.kind.for_each_operand(|operand| {
        if type_at(function, operand.source).is_some_and(is_reference) {
            check_transport(
                program,
                function,
                state,
                operand,
                &active,
                infos,
                diagnostics,
            );
            return;
        }
        let roots = roots_for_owner(function, state, operand);
        let access = if matches!(operand.mode, UseMode::Share | UseMode::Consume) {
            Access::Share
        } else {
            Access::Borrow
        };
        if let Some(conflict) = active_conflict(&roots.roots, access, &active, &BTreeSet::new()) {
            diagnostics.push(conflict_diagnostic(
                operand.span.or(block.terminator.span),
                "use",
                (function, program),
                conflict,
            ));
        }
    });
}

// A handle can be relocated, or explicitly reborrowed at a fresh loan site.
// Copying it would give two handles the same loan identity and bypass freezing.
fn check_transport(
    program: &Program,
    function: &Function,
    state: &State,
    operand: &Operand,
    active: &ActiveLoans<'_>,
    infos: &HashMap<LoanKey, LoanInfo>,
    diagnostics: &mut Vec<Pending>,
) {
    if operand.mode != UseMode::Consume {
        diagnostics.push(diagnostic(2, operand.span, "reference handle transport requires Consume; use an explicit Borrow instruction to reborrow"));
        return;
    }
    let provenance = operand_provenance(function, state, operand);
    let own = parent_closure(&provenance.loans, infos);
    let access = match type_at(function, operand.source) {
        Some(Type::Reference { access, .. }) => *access,
        _ => Access::Share,
    };
    if let Some(conflict) = active_conflict(&provenance.roots, access, active, &own) {
        diagnostics.push(conflict_diagnostic(
            operand.span,
            "move a reference to",
            (function, program),
            conflict,
        ));
    }
}

fn loan_conflicts(new_access: Access, active_access: Access) -> bool {
    new_access == Access::Share || active_access == Access::Share
}

fn parent_closure<'r>(
    roots: &'r BTreeSet<LoanKey>,
    infos: &HashMap<LoanKey, LoanInfo>,
) -> Cow<'r, BTreeSet<LoanKey>> {
    parent_closure_by(roots, |key| infos.get(key))
}

fn parent_closure_by<'a, 'r>(
    roots: &'r BTreeSet<LoanKey>,
    lookup: impl Fn(&LoanKey) -> Option<&'a LoanInfo>,
) -> Cow<'r, BTreeSet<LoanKey>> {
    // Provenance often contains every ancestor already. Allocate only
    // when convergence supplied extra parents, and visit each key once.
    let mut result = Cow::Borrowed(roots);
    let mut queue = VecDeque::new();
    let mut initial = roots.iter().copied();
    while let Some(key) = initial.next().or_else(|| queue.pop_front()) {
        if let Some(info) = lookup(&key) {
            for parent in &info.parents {
                if !result.contains(parent) {
                    result.to_mut().insert(*parent);
                    queue.push_back(*parent);
                }
            }
        }
    }
    result
}

fn immutable_root(function: &Function, roots: &BTreeSet<Place>) -> bool {
    roots.iter().any(|place| match &place.root {
        Root::Local(local) => function
            .locals
            .get(*local as usize)
            .is_some_and(|local| !local.mutable),
        Root::Value(_) => true,
        Root::Parameter(_) | Root::External => false,
    })
}

/// The first (by loan identity, so output is stable) live loan that conflicts
/// with `access` to `roots`, together with the overlapping places.
fn active_conflict(
    roots: &BTreeSet<Place>,
    access: Access,
    active: &ActiveLoans<'_>,
    exempt: &BTreeSet<LoanKey>,
) -> Option<Conflict> {
    active
        .iter()
        .filter(|(key, loan)| {
            loan.direct && !exempt.contains(key) && loan_conflicts(access, loan.info.access)
        })
        .find_map(|(key, loan)| {
            let info = loan.info;
            roots.iter().find_map(|a| {
                info.roots
                    .iter()
                    .find(|b| places_may_overlap(a, b))
                    .map(|b| Conflict {
                        key: *key,
                        loan_place: b.clone(),
                        access_place: a.clone(),
                        loan_access: info.access,
                        origin: info.origin,
                    })
            })
        })
}

/// A pair of overlapping places from two root sets, for call-argument conflicts.
fn first_overlap<'a>(
    left: &'a BTreeSet<Place>,
    right: &'a BTreeSet<Place>,
) -> Option<(&'a Place, &'a Place)> {
    left.iter().find_map(|a| {
        right
            .iter()
            .find(|b| places_may_overlap(a, b))
            .map(|b| (a, b))
    })
}

fn source_provenance<'a>(
    function: &Function,
    state: &'a State,
    operand: &Operand,
) -> Cow<'a, Provenance> {
    if type_at(function, operand.source).is_some_and(is_reference) {
        Cow::Borrowed(operand_provenance(function, state, operand))
    } else {
        Cow::Owned(roots_for_owner(function, state, operand))
    }
}

#[allow(clippy::too_many_arguments)]
fn check_reference_read(
    program: &Program,
    function: &Function,
    state: &State,
    reference: &Operand,
    span: Option<Span>,
    active_before: &ActiveLoans<'_>,
    infos: &HashMap<LoanKey, LoanInfo>,
    diagnostics: &mut Vec<Pending>,
) {
    let provenance = operand_provenance(function, state, reference);
    let own = parent_closure(&provenance.loans, infos);
    if let Some(conflict) = active_conflict(&provenance.roots, Access::Borrow, active_before, &own)
    {
        diagnostics.push(conflict_diagnostic(
            span,
            "read",
            (function, program),
            conflict,
        ));
    }
}

#[allow(clippy::too_many_arguments)]
fn check_write_reference(
    program: &Program,
    function: &Function,
    instruction: &Instruction,
    reference: &Operand,
    state: &State,
    active_before: &ActiveLoans<'_>,
    infos: &HashMap<LoanKey, LoanInfo>,
    diagnostics: &mut Vec<Pending>,
) {
    if let Source::Local(local) = reference.source {
        if !function.locals[local.0 as usize].mutable && !function.parameter_locals.contains(&local)
        {
            diagnostics.push(diagnostic(
                4,
                instruction.span,
                "cannot write through an immutable reference handle local",
            ));
        }
    }
    let provenance = operand_provenance(function, state, reference);
    if immutable_root(function, &provenance.roots) {
        diagnostics.push(diagnostic(
            5,
            instruction.span,
            "cannot write through Share access to an immutable owner",
        ));
    }
    let own = parent_closure(&provenance.loans, infos);
    if let Some(conflict) = active_conflict(&provenance.roots, Access::Share, active_before, &own) {
        diagnostics.push(conflict_diagnostic(
            instruction.span,
            "write",
            (function, program),
            conflict,
        ));
    }
}

/// Immutable facts shared by every instruction of the checked function.
pub(super) struct InstructionContext<'a> {
    pub(super) program: &'a Program,
    pub(super) function: &'a Function,
    pub(super) infos: &'a HashMap<LoanKey, LoanInfo>,
    pub(super) consts: &'a [Option<u128>],
    pub(super) intermediates: &'a HashSet<u32>,
}

pub(super) fn check_instruction(
    context: &InstructionContext<'_>,
    instruction: &Instruction,
    state: &State,
    active_before: &ActiveLoans<'_>,
    active_after: &ActiveLoans<'_>,
    diagnostics: &mut Vec<Pending>,
) {
    let InstructionContext {
        program,
        function,
        infos,
        consts,
        intermediates,
    } = *context;
    let transported = match &instruction.kind {
        InstructionKind::Capture(operand) | InstructionKind::Assign { value: operand, .. } => {
            Some(operand)
        }
        InstructionKind::EnumNew { payload, .. } => payload.first(),
        _ => None,
    };
    if let Some(operand) =
        transported.filter(|op| type_at(function, op.source).is_some_and(is_reference))
    {
        check_transport(
            program,
            function,
            state,
            operand,
            active_before,
            infos,
            diagnostics,
        );
    }
    if let InstructionKind::StringView {
        error: Some(reference),
        ..
    } = &instruction.kind
    {
        check_write_reference(
            program,
            function,
            instruction,
            reference,
            state,
            active_before,
            infos,
            diagnostics,
        );
    }
    match &instruction.kind {
        InstructionKind::Borrow {
            loan,
            owner,
            access,
        }
        | InstructionKind::StringView {
            loan,
            access,
            source: owner,
            ..
        }
        | InstructionKind::ElementAddr {
            loan,
            base: owner,
            access,
            ..
        }
        | InstructionKind::FieldAddr {
            loan,
            base: owner,
            access,
            ..
        }
        | InstructionKind::VariantAddr {
            loan,
            base: owner,
            access,
            ..
        } => {
            if *access == Access::Share {
                if let Source::Local(local) = owner.source {
                    if is_reference(&function.locals[local.0 as usize].ty)
                        && !function.locals[local.0 as usize].mutable
                        && !function.parameter_locals.contains(&local)
                    {
                        diagnostics.push(diagnostic(4, instruction.span, "cannot reborrow Share access through an immutable reference handle local"));
                    }
                }
            }
            let provenance = address_provenance(function, state, instruction, consts)
                .expect("address instruction")
                .0;
            let ancestors = parent_closure(&provenance.loans, infos);
            if *access == Access::Share && immutable_root(function, &provenance.roots) {
                diagnostics.push(diagnostic(
                    5,
                    instruction.span,
                    "cannot create Share access to an immutable owner",
                ));
            }
            let repeated_site = (*access == Access::Share
                || matches!(instruction.kind, InstructionKind::StringView { .. }))
                && active_before.contains_key(&LoanKey::Site(loan.0));
            if repeated_site {
                diagnostics.push(diagnostic(
                    5,
                    instruction.span,
                    if matches!(instruction.kind, InstructionKind::StringView { .. }) {
                        "String view loan site is re-entered while an earlier view remains live"
                    } else {
                        "Share loan site is re-entered while an earlier instance remains live"
                    },
                ));
            }
            let transient = instruction
                .output
                .is_some_and(|output| intermediates.contains(&output.0));
            let mut ignore = ancestors;
            if *access == Access::Share && has_dynamic_step(&provenance.roots) {
                if let Some(partner) = swap_partner_operand(function, instruction.output) {
                    let partner_prov = operand_provenance(function, state, &partner);
                    if has_dynamic_step(&partner_prov.roots) {
                        ignore
                            .to_mut()
                            .extend(parent_closure(&partner_prov.loans, infos).iter().copied());
                    }
                }
            }
            if let Some(conflict) =
                active_conflict(&provenance.roots, *access, active_before, &ignore)
            {
                if !repeated_site && !transient {
                    let mut pending = conflict_diagnostic(
                        instruction.span,
                        address_action(function, instruction.output, *access),
                        (function, program),
                        conflict,
                    );
                    if let (Some(span), true) =
                        (instruction.span, feeds_swap(function, instruction.output))
                    {
                        pending.diagnostic.labels.push(Label {
                            span,
                            message: "swap needs two disjoint places; dynamic indices into the same collection are not provably disjoint".into(),
                        });
                    }
                    diagnostics.push(pending);
                }
            }
        }
        InstructionKind::Load { reference }
        | InstructionKind::ListLen { source: reference }
        | InstructionKind::ListCapacity { source: reference }
        | InstructionKind::CollectionSearch {
            source: reference, ..
        }
        | InstructionKind::ListGet {
            source: reference, ..
        }
        | InstructionKind::ListRead {
            source: reference, ..
        }
        | InstructionKind::StringLen { source: reference }
        | InstructionKind::StringIsCharBoundary {
            source: reference, ..
        }
        | InstructionKind::StringByteAt {
            source: reference, ..
        }
        | InstructionKind::ValidateUtf8 {
            source: reference, ..
        }
        | InstructionKind::StringScalarAt {
            source: reference, ..
        }
        | InstructionKind::StringScalarRead {
            source: reference, ..
        } if type_at(function, reference.source).is_some_and(is_reference) => {
            check_reference_read(
                program,
                function,
                state,
                reference,
                instruction.span,
                active_before,
                infos,
                diagnostics,
            );
        }
        InstructionKind::StringSearch {
            source,
            needle,
            start,
            ..
        } => {
            for reference in [Some(source), Some(needle)]
                .into_iter()
                .flatten()
                .chain(start.iter())
            {
                check_reference_read(
                    program,
                    function,
                    state,
                    reference,
                    instruction.span,
                    active_before,
                    infos,
                    diagnostics,
                );
            }
        }
        InstructionKind::InitConcatString { strings, .. }
        | InstructionKind::StringEquals { strings } => {
            for reference in strings {
                check_reference_read(
                    program,
                    function,
                    state,
                    reference,
                    instruction.span,
                    active_before,
                    infos,
                    diagnostics,
                );
            }
        }
        InstructionKind::AppendString { owner, suffix } => {
            let provenance = operand_provenance(function, state, owner);
            if immutable_root(function, &provenance.roots) {
                diagnostics.push(diagnostic(
                    5,
                    instruction.span,
                    "cannot write through Share access to an immutable owner",
                ));
            }
            let own = parent_closure(&provenance.loans, infos);
            if let Some(conflict) =
                active_conflict(&provenance.roots, Access::Share, active_before, &own)
            {
                diagnostics.push(conflict_diagnostic(
                    instruction.span,
                    "write",
                    (function, program),
                    conflict,
                ));
            }
            check_reference_read(
                program,
                function,
                state,
                suffix,
                instruction.span,
                active_before,
                infos,
                diagnostics,
            );
        }
        InstructionKind::InitInterpolatedString { parts, .. } => {
            for part in parts {
                let reference = match part {
                    memobits_ir::InterpolationPart::Value(reference)
                    | memobits_ir::InterpolationPart::FormattedValue(reference, _) => reference,
                    memobits_ir::InterpolationPart::Text(_) => continue,
                };
                if type_at(function, reference.source).is_some_and(is_reference) {
                    check_reference_read(
                        program,
                        function,
                        state,
                        reference,
                        instruction.span,
                        active_before,
                        infos,
                        diagnostics,
                    );
                }
            }
        }
        InstructionKind::ReplaceStringField { target, field, .. } => {
            let local = &function.locals[target.0 as usize];
            let mut exempt = BTreeSet::new();
            let root = if matches!(
                local.ty,
                Type::Reference {
                    access: Access::Share,
                    ..
                }
            ) && function.parameter_locals.contains(target)
            {
                // The replacement writes through this parameter's own loan.
                // Reborrows of the field must still conflict.
                exempt.insert(LoanKey::Parameter(target.0));
                Root::Parameter(target.0)
            } else {
                Root::Local(target.0)
            };
            let roots = BTreeSet::from([Place {
                root,
                path: vec![Step::Field(*field)],
            }]);
            if let Some(conflict) = active_conflict(&roots, Access::Share, active_before, &exempt) {
                diagnostics.push(conflict_diagnostic(
                    instruction.span,
                    "write",
                    (function, program),
                    conflict,
                ));
            }
        }
        InstructionKind::SwapPlaces { left, right } => {
            let left_prov = operand_provenance(function, state, left);
            let right_prov = operand_provenance(function, state, right);
            let dynamic_pair =
                has_dynamic_step(&left_prov.roots) && has_dynamic_step(&right_prov.roots);
            for (provenance, other_prov) in [(left_prov, right_prov), (right_prov, left_prov)] {
                if immutable_root(function, &provenance.roots) {
                    diagnostics.push(diagnostic(
                        5,
                        instruction.span,
                        "cannot write through Share access to an immutable owner",
                    ));
                }
                let mut own = parent_closure(&provenance.loans, infos);
                if dynamic_pair {
                    own.to_mut()
                        .extend(parent_closure(&other_prov.loans, infos).iter().copied());
                }
                if let Some(conflict) =
                    active_conflict(&provenance.roots, Access::Share, active_before, &own)
                {
                    diagnostics.push(conflict_diagnostic(
                        instruction.span,
                        "write",
                        (function, program),
                        conflict,
                    ));
                }
            }
        }
        InstructionKind::Store { reference, .. } => {
            check_write_reference(
                program,
                function,
                instruction,
                reference,
                state,
                active_before,
                infos,
                diagnostics,
            );
        }
        InstructionKind::EndStructLocal { local }
        | InstructionKind::EndStringLocal { local }
        | InstructionKind::EndListLocal { local } => {
            let roots = BTreeSet::from([Place::whole(Root::Local(local.0))]);
            if let Some(conflict) =
                active_conflict(&roots, Access::Share, active_after, &BTreeSet::new())
            {
                diagnostics.push(conflict_diagnostic(
                    instruction.span,
                    "end the scope of",
                    (function, program),
                    conflict,
                ));
            }
        }
        InstructionKind::ListPush { target, .. }
        | InstructionKind::ListPop { target }
        | InstructionKind::ListClear { target }
        | InstructionKind::ListReserve { target, .. }
        | InstructionKind::ListTryReserve { target, .. }
        | InstructionKind::ListShrink { target }
        | InstructionKind::ListRemove { target, .. }
        | InstructionKind::ListInsert { target, .. } => {
            let receiver = Operand {
                source: Source::Local(*target),
                mode: UseMode::Share,
                span: instruction.span,
            };
            let provenance = source_provenance(function, state, &receiver);
            let own = parent_closure(&provenance.loans, infos);
            if let Some(conflict) =
                active_conflict(&provenance.roots, Access::Share, active_before, &own)
            {
                diagnostics.push(conflict_diagnostic(
                    instruction.span,
                    match instruction.kind {
                        InstructionKind::ListPop { .. } => "pop from",
                        InstructionKind::ListClear { .. } => "clear",
                        InstructionKind::ListReserve { .. } => "reserve on",
                        InstructionKind::ListTryReserve { .. } => "try_reserve on",
                        InstructionKind::ListShrink { .. } => "shrink",
                        InstructionKind::ListRemove { .. } => "remove from",
                        InstructionKind::ListInsert { .. } => "insert into",
                        _ => "push to",
                    },
                    (function, program),
                    conflict,
                ));
            }
        }
        InstructionKind::Assign { target, .. } => {
            let roots = BTreeSet::from([Place::whole(Root::Local(target.0))]);
            if let Some(conflict) =
                active_conflict(&roots, Access::Share, active_after, &BTreeSet::new())
            {
                diagnostics.push(conflict_diagnostic(
                    instruction.span,
                    "assign to",
                    (function, program),
                    conflict,
                ));
            }
        }
        _ => {}
    }

    // Borrow creation and reference dereferences have their own access rules.
    // Every other owner operand still reads (or consumes) the owner directly.
    instruction.kind.for_each_operand(|operand| {
        let is_borrow_owner = match &instruction.kind {
            InstructionKind::Borrow { owner, .. } => std::ptr::eq(owner, operand),
            InstructionKind::ElementAddr { base, .. }
            | InstructionKind::FieldAddr { base, .. }
            | InstructionKind::VariantAddr { base, .. } => std::ptr::eq(base, operand),
            _ => false,
        };
        if is_borrow_owner || type_at(function, operand.source).is_some_and(is_reference) {
            return;
        }
        let provenance = roots_for_owner(function, state, operand);
        let access = if matches!(operand.mode, UseMode::Consume | UseMode::Share) {
            Access::Share
        } else {
            Access::Borrow
        };
        if let Some(conflict) =
            active_conflict(&provenance.roots, access, active_before, &BTreeSet::new())
        {
            let action = match operand.mode {
                UseMode::Consume
                    if matches!(instruction.kind, InstructionKind::DropLocal { .. }) =>
                {
                    "drop"
                }
                UseMode::Consume => "move",
                UseMode::Share => "share",
                UseMode::Read | UseMode::Borrow => "read",
            };
            diagnostics.push(conflict_diagnostic(
                operand.span.or(instruction.span),
                action,
                (function, program),
                conflict,
            ));
        }
    });

    if let InstructionKind::Call { callee, arguments } = &instruction.kind {
        check_call(
            program,
            function,
            callee,
            arguments,
            state,
            active_before,
            instruction,
            diagnostics,
        );
    }
}

pub(super) fn function_signature<'a>(
    program: &'a Program,
    function: &'a Function,
    callee: &Operand,
) -> Option<&'a memobits_ir::Signature> {
    match callee.source {
        Source::Function(id) => program.functions.get(id.0 as usize).map(|f| &f.signature),
        Source::Local(_) | Source::Value(_) => match type_at(function, callee.source) {
            Some(Type::Function(signature)) => Some(signature),
            _ => None,
        },
    }
}

#[allow(clippy::too_many_arguments)]
fn check_call(
    program: &Program,
    function: &Function,
    callee: &Operand,
    arguments: &[Operand],
    state: &State,
    active: &ActiveLoans<'_>,
    instruction: &Instruction,
    diagnostics: &mut Vec<Pending>,
) {
    let Some(signature) = function_signature(program, function, callee) else {
        return;
    };
    let mut call_loans = Vec::new();
    for (argument, parameter) in arguments.iter().zip(&signature.parameters) {
        if parameter.access == Access::Owned {
            continue;
        }
        if parameter.access == Access::Share {
            if let Source::Local(local) = argument.source {
                if is_reference(&function.locals[local.0 as usize].ty)
                    && !function.locals[local.0 as usize].mutable
                    && !function.parameter_locals.contains(&local)
                {
                    diagnostics.push(diagnostic(
                        4,
                        argument.span.or(instruction.span),
                        "cannot pass Share access through an immutable reference handle local",
                    ));
                }
            }
        }
        let provenance = source_provenance(function, state, argument);
        if parameter.access == Access::Share && immutable_root(function, &provenance.roots) {
            diagnostics.push(diagnostic(
                5,
                argument.span.or(instruction.span),
                "cannot pass an immutable owner with Share access",
            ));
        }
        call_loans.push((argument, parameter.access, provenance));
    }

    // The ancestor set is identical for every argument at this call.
    // Conflicts between the arguments themselves are reported pairwise below.
    let mut own = BTreeSet::new();
    for (_, _, other) in &call_loans {
        own.extend(
            parent_closure_by(&other.loans, |key| active.get(key).map(|loan| loan.info))
                .iter()
                .copied(),
        );
    }
    for index in 0..call_loans.len() {
        let (argument, access, provenance) = &call_loans[index];
        if let Some(conflict) = active_conflict(&provenance.roots, *access, active, &own) {
            diagnostics.push(conflict_diagnostic(
                argument.span.or(instruction.span),
                access_verb(*access),
                (function, program),
                conflict,
            ));
        }
        for (other_argument, other_access, other_provenance) in call_loans.iter().skip(index + 1) {
            if let Some((place, other)) = first_overlap(&provenance.roots, &other_provenance.roots)
                .filter(|_| loan_conflicts(*access, *other_access))
            {
                let name = place_name(function, program, place);
                let mut pending = diagnostic(
                    5,
                    other_argument.span.or(instruction.span),
                    format!(
                        "cannot {} {name} while another argument of this call already {}s it",
                        access_verb(*other_access),
                        access_verb(*access),
                    ),
                );
                if let Some(span) = argument.span.or(instruction.span) {
                    pending.diagnostic.labels.push(Label {
                        span,
                        message: format!("{name} is {} here first", loan_state(*access)),
                    });
                }
                pending.diagnostic.help = index_help(place, other);
                pending.preferred = true;
                diagnostics.push(pending);
            }
        }
    }
}

fn has_dynamic_step(roots: &BTreeSet<Place>) -> bool {
    roots
        .iter()
        .any(|place| place.path.iter().any(|step| matches!(step, Step::Dynamic)))
}

fn swap_partner_operand(function: &Function, output: Option<ValueId>) -> Option<Operand> {
    let output = output?;
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .find_map(|instruction| match &instruction.kind {
            InstructionKind::SwapPlaces { left, right } => {
                if left.source == Source::Value(output) {
                    Some(*right)
                } else if right.source == Source::Value(output) {
                    Some(*left)
                } else {
                    None
                }
            }
            _ => None,
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parent_closure_borrows_complete_cycles_and_expands_partial_sets() {
        let keys = [LoanKey::Site(0), LoanKey::Site(1), LoanKey::Site(2)];
        let infos = HashMap::from(keys.map(|key| {
            let LoanKey::Site(index) = key else {
                unreachable!()
            };
            (
                key,
                LoanInfo {
                    roots: BTreeSet::new(),
                    parents: BTreeSet::from([keys[(index as usize + 1) % keys.len()]]),
                    access: Access::Borrow,
                    origin: None,
                },
            )
        }));
        let complete = BTreeSet::from(keys);
        assert!(matches!(
            parent_closure(&complete, &infos),
            Cow::Borrowed(_)
        ));
        let partial = BTreeSet::from([keys[0]]);
        assert_eq!(parent_closure(&partial, &infos).as_ref(), &complete);
        assert_eq!(partial.len(), 1);
    }
}
