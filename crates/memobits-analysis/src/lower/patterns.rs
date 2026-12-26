//! Decision-tree pattern and match lowering.
use super::*;

/// A pattern that tests nothing: `_`, a binding, or a tuple of such.
fn irrefutable_pattern(pattern: &MatchPattern) -> bool {
    match pattern {
        MatchPattern::Wildcard | MatchPattern::Bind(_) => true,
        // A tuple has one constructor: it tests nothing by itself.
        MatchPattern::Tuple(args) => args.iter().all(irrefutable_pattern),
        MatchPattern::At(_, nested) => irrefutable_pattern(nested),
        MatchPattern::Unbox(_, nested) => irrefutable_pattern(nested),
        MatchPattern::Variant { .. } | MatchPattern::Literal(_) | MatchPattern::Range { .. } => {
            false
        }
        // Alternatives are expanded before lowering; kept for completeness.
        MatchPattern::Or(alternatives) => alternatives.iter().any(irrefutable_pattern),
    }
}
/// A pattern that binds nothing and takes no part of the value: `_` or a
/// literal (whose test has already passed at a leaf).
fn ignores_value(pattern: &MatchPattern) -> bool {
    matches!(
        pattern,
        MatchPattern::Wildcard | MatchPattern::Literal(_) | MatchPattern::Range { .. }
    )
}

fn integer_bounds(kind: Primitive) -> Option<(i128, i128)> {
    Some(match kind {
        Primitive::I8 => (i8::MIN as i128, i8::MAX as i128),
        Primitive::I16 => (i16::MIN as i128, i16::MAX as i128),
        Primitive::I32 => (i32::MIN as i128, i32::MAX as i128),
        Primitive::I64 => (i64::MIN as i128, i64::MAX as i128),
        Primitive::U8 => (0, u8::MAX as i128),
        Primitive::U16 => (0, u16::MAX as i128),
        Primitive::U32 => (0, u32::MAX as i128),
        Primitive::U64 => (0, u64::MAX as i128),
        _ => return None,
    })
}

fn integer_pattern_interval(pattern: &MatchPattern, domain: (i128, i128)) -> Option<(i128, i128)> {
    let range = match pattern {
        MatchPattern::Wildcard | MatchPattern::Bind(_) => domain,
        MatchPattern::Range { low, high } => (*low, *high),
        MatchPattern::Literal(PatternLiteral::Integer(value)) => {
            let value = value.parse().ok()?;
            (value, value)
        }
        _ => return None,
    };
    let clipped = (range.0.max(domain.0), range.1.min(domain.1));
    (clipped.0 <= clipped.1).then_some(clipped)
}

static MATCH_WILDCARD: MatchPattern = MatchPattern::Wildcard;
/// Alias bindings do not affect pattern tests; the full pattern retains them
/// for binding at the successful leaf.
fn decision_pattern(pattern: &MatchPattern) -> &MatchPattern {
    match pattern {
        MatchPattern::At(_, nested) => decision_pattern(nested),
        MatchPattern::Unbox(_, nested) => decision_pattern(nested),
        other => other,
    }
}
/// One row of the match pattern matrix: the arm and its remaining patterns,
/// one per occurrence still to inspect.
#[derive(Clone)]
struct MatchRow<'p> {
    arm: usize,
    patterns: Vec<&'p MatchPattern>,
    /// The whole or-free alternative this row stands for; its bindings are
    /// bound at the leaf.
    full: &'p MatchPattern,
    /// The same alternative over guard-phase locals (a guarded arm of a
    /// consuming match).
    guard_full: Option<&'p MatchPattern>,
}
impl<'p> MatchRow<'p> {
    /// The row with its pattern at `column` replaced by `replacement`.
    fn replacing(&self, column: usize, replacement: Vec<&'p MatchPattern>) -> Self {
        let mut patterns = self.patterns.clone();
        patterns.splice(column..=column, replacement);
        Self {
            patterns,
            ..self.clone()
        }
    }
}
/// What the leaves of one match's decision tree need.
struct MatchPlan {
    /// The block of each arm's body, entered from its leaves.
    bodies: Vec<BlockId>,
    /// The hidden owner of a consuming match.
    owner: Option<LocalId>,
    /// The local the decision phase reads: the owner, or a reference.
    root: LocalId,
    root_ty: Type,
}
/// A value a match still inspects: a local holding a reference to it.
#[derive(Clone)]
struct MatchOccurrence {
    reference: LocalId,
    ty: Type,
    /// `reference` is the consuming match's owner itself, not a reference to
    /// it: its tag is read in place, as the ownership validator expects.
    direct_owner: bool,
}

impl<'a> Builder<'a> {
    /// `match` over an enum or tuple, with patterns nested to any depth.
    ///
    /// The scrutinee lives in one place for the whole match: a hidden owner
    /// local (consuming match) or a reference to the matched place (in-place
    /// match). The decision phase only reads: it compiles the pattern matrix
    /// into a tree of `EnumTag` / `Switch` blocks, deriving a reference to
    /// each nested payload it must test with `VariantAddr` / `FieldAddr`.
    /// Each leaf binds for the arm it selected, then jumps to that arm's body
    /// block, which is lowered exactly once. A consuming match moves each
    /// bound payload out of the scrutinee (the last extraction from a value
    /// consumes it) and releases every unbound owned part exactly once; an
    /// in-place match copies primitive payloads and lends aggregates.
    pub(super) fn lower_match(
        &mut self,
        expr: &Expr,
        scrutinee: &Expr,
        arms: &[MatchArm],
    ) -> Option<Operand> {
        let (sink, own_sink) = self.take_value_sink(expr);
        let fact = self.matches[&self.id(expr)];
        let span = scrutinee.span;
        // `owner` is the hidden owner of a consuming match; `root` is the
        // local the decision phase reads (the owner, or the reference to the
        // matched place of an in-place match).
        let (owner, root, root_ty) = if fact.borrowed {
            let scrutinee_ty = self.ty(scrutinee);
            let depth = self.box_depth(scrutinee);
            let reference = if depth > 0
                || matches!(
                    scrutinee.kind,
                    ExprKind::Index { .. } | ExprKind::Field { .. }
                )
                || (matches!(scrutinee.kind, ExprKind::Path(_))
                    && matches!(scrutinee_ty, Some(Type::Enum(_))))
            {
                // A reference-producing call or block is already a place
                // handle. Evaluate it once before addressing its boxed value.
                let (root, mut projections) =
                    if matches!(self.ty(scrutinee), Some(Type::Reference { .. }))
                        && !matches!(
                            scrutinee.kind,
                            ExprKind::Path(_) | ExprKind::Index { .. } | ExprKind::Field { .. }
                        )
                    {
                        (self.lower_expr(scrutinee)?, Vec::new())
                    } else {
                        self.lower_place(scrutinee)?
                    };
                for _ in 0..depth {
                    projections.push(Projection::Deref);
                }
                if projections.is_empty() {
                    // A named local is borrowed whole and read in place.
                    self.borrow(root, Access::Borrow)?
                } else {
                    self.address_chain(root, &projections, Access::Borrow, span)?
                }
            } else if matches!(scrutinee_ty, Some(Type::String)) {
                // Matched in place: the string is read, never moved.
                self.lower_read_receiver(scrutinee)?
            } else if let Some(ty @ Type::Primitive(_)) = scrutinee_ty {
                // A scalar is copied into a hidden cell the tests read.
                let value = self.lower_expr(scrutinee)?;
                let value = self.scalar(value)?;
                // A copy: matching never consumes the variable it reads.
                let value = self.owned(value)?;
                let cell = self.hidden_local("match scrutinee", ty, span);
                self.emit(
                    span,
                    InstructionKind::Assign {
                        target: cell,
                        value,
                        initialize: true,
                    },
                    None,
                );
                self.borrow(op(Source::Local(cell), span), Access::Borrow)?
            } else {
                let value = self.lower_expr(scrutinee)?;
                match self.operand_type(value) {
                    // A reference to a string is re-borrowed read-only.
                    Some(Type::Reference { inner, .. }) if *inner == Type::String => {
                        self.borrow(value, Access::Borrow)?
                    }
                    _ => value,
                }
            };
            let Some(Type::Reference { inner, .. }) = self.operand_type(reference) else {
                unreachable!("checked borrowing match scrutinee")
            };
            let root = match reference.source {
                Source::Local(local) => local,
                _ => {
                    let local = self.hidden_local(
                        "match scrutinee",
                        self.operand_type(reference)
                            .expect("typed match scrutinee reference"),
                        span,
                    );
                    self.emit(
                        span,
                        InstructionKind::Assign {
                            target: local,
                            value: consume(reference),
                            initialize: true,
                        },
                        None,
                    );
                    local
                }
            };
            (None, root, *inner)
        } else {
            let mut source = self.lower_expr(scrutinee)?;
            if let Some(option_ty) = self.match_unboxes.get(&self.id(expr)).cloned() {
                // An owned box is consumed: its value is the scrutinee.
                let Some(Type::Box(inner)) = self.operand_type(source) else {
                    unreachable!("checked owned box scrutinee")
                };
                source = self.take_box_value(source, option_ty, *inner, span)?;
            }
            let Some(ty @ (Type::Enum(_) | Type::Struct(_))) = self.operand_type(source) else {
                unreachable!("checked match scrutinee")
            };
            let cell = self.hidden_local("match scrutinee", ty.clone(), span);
            let moved = self.owned(source)?;
            self.emit(
                span,
                InstructionKind::Assign {
                    target: cell,
                    value: moved,
                    initialize: true,
                },
                None,
            );
            (Some(cell), cell, ty)
        };
        let join_id = self.new_block();
        let parameter = self.ty(expr).filter(|_| sink.is_none()).map(|ty| {
            let id = self.new_value(ty);
            self.function.blocks[join_id.0 as usize].parameters.push(id);
            id
        });
        let plan = MatchPlan {
            bodies: arms.iter().map(|_| self.new_block()).collect(),
            owner,
            root,
            root_ty: root_ty.clone(),
        };
        // One row per alternative of every `|`, all sharing the arm's body.
        let rows = fact
            .arms
            .iter()
            .enumerate()
            .flat_map(|(arm, fact)| {
                fact.alternatives
                    .iter()
                    .enumerate()
                    .map(move |(index, alternative)| MatchRow {
                        arm,
                        patterns: vec![alternative],
                        full: alternative,
                        guard_full: fact.guard_alternatives.get(index),
                    })
            })
            .collect();
        self.decide_match(
            &plan,
            rows,
            vec![MatchOccurrence {
                reference: root,
                ty: root_ty,
                direct_owner: owner.is_some(),
            }],
            true,
            arms,
            span,
        )?;
        let mut reaches = false;
        for ((arm, arm_fact), body) in arms.iter().zip(&fact.arms).zip(&plan.bodies) {
            let scope_start = self.owned_locals.len();
            self.current = Some(*body);
            // The leaves bound this arm's locals; the body owns their cleanup.
            let mut bindings = Vec::new();
            arm_fact.pattern.collect_bindings(&mut bindings);
            for local in bindings {
                let ty = &self.function.locals[local.0 as usize].ty;
                if matches!(ty, Type::String | Type::List(_) | Type::Box(_))
                    || self.is_string_owner_struct(ty)
                {
                    self.owned_locals.push(local);
                }
            }
            if let Some(sink) = &sink {
                if self.lower_branch_into(&arm.body, sink).is_some() {
                    self.end_owned_locals(scope_start, arm.body.span);
                    self.goto(join_id, Vec::new(), arm.body.span);
                    reaches = true;
                }
            } else if let Some(value) = self.lower_expr(&arm.body) {
                if let Some(value) = self.preserve_scope_result(value, scope_start) {
                    self.end_owned_locals(scope_start, arm.body.span);
                    self.join(join_id, value, arm.body.span);
                    reaches = true;
                }
            }
            self.owned_locals.truncate(scope_start);
        }
        self.current = reaches.then_some(join_id);
        if sink.is_some() {
            return self.finish_value_sink(expr, own_sink, reaches);
        }
        parameter.map(|id| op(Source::Value(id), expr.span))
    }
    /// Compile the pattern matrix `rows` over the `occurrences` (the values
    /// still to inspect) into decision blocks; every leaf binds for the first
    /// row that matches and jumps to that arm's body. `owner_in_scope` says
    /// whether the consuming match's owner is still a live owner at this
    /// point: a `Switch` on the owner drops it on edges whose variant owns
    /// no heap storage, which the ownership validator mirrors.
    #[allow(clippy::too_many_arguments)]
    fn decide_match(
        &mut self,
        plan: &MatchPlan,
        rows: Vec<MatchRow<'a>>,
        occurrences: Vec<MatchOccurrence>,
        owner_in_scope: bool,
        arms: &[MatchArm],
        span: Span,
    ) -> Option<()> {
        let current = self.current.expect("match decision block");
        let rows: Vec<_> = rows
            .into_iter()
            .map(|mut row| {
                row.patterns
                    .iter_mut()
                    .for_each(|pattern| *pattern = decision_pattern(pattern));
                row
            })
            .collect();
        let Some(first) = rows.first() else {
            // Exhaustiveness is proven before lowering; no value reaches here.
            self.finish(current, TerminatorKind::Unreachable, Some(span));
            return Some(());
        };
        let Some(column) = first
            .patterns
            .iter()
            .position(|pattern| !irrefutable_pattern(pattern))
        else {
            let arm = first.arm;
            let pattern_span = arms[arm].pattern.span;
            let pattern = first.full;
            let Some(guard) = arms[arm].guard.as_ref() else {
                self.bind_arm(plan, pattern, owner_in_scope, pattern_span)?;
                self.goto(plan.bodies[arm], Vec::new(), pattern_span);
                return Some(());
            };
            // A guarded arm: bind read-only views for the guard (nothing is
            // moved yet), test it, and only on success take the arm for real.
            // On failure matching resumes with the rows after this one.
            let view = match plan.owner {
                None => pattern,
                Some(_) => first.guard_full.expect("guard-phase pattern"),
            };
            let mut reference = op(Source::Local(plan.root), pattern_span);
            reference.mode = UseMode::Borrow;
            self.bind_in_place(view, reference, &plan.root_ty, pattern_span)?;
            let scope_start = self.owned_locals.len();
            let held = self.lower_expr(guard);
            let Some(held) = held else {
                // The guard itself never completes.
                self.owned_locals.truncate(scope_start);
                return Some(());
            };
            let held = self.scalar(held)?;
            let held = self.capture(held)?;
            self.end_owned_locals(scope_start, guard.span);
            self.owned_locals.truncate(scope_start);
            let taken = self.new_block();
            let failed = self.new_block();
            let current = self.current.expect("guard block");
            let edge = |target| Edge {
                target,
                arguments: Vec::new(),
            };
            self.finish(
                current,
                TerminatorKind::Branch {
                    condition: read(held),
                    then_edge: edge(taken),
                    else_edge: edge(failed),
                },
                Some(guard.span),
            );
            self.current = Some(taken);
            if plan.owner.is_some() {
                self.bind_arm(plan, pattern, owner_in_scope, pattern_span)?;
            }
            self.goto(plan.bodies[arm], Vec::new(), pattern_span);
            self.current = Some(failed);
            let rest: Vec<MatchRow<'a>> = rows[1..].to_vec();
            return self.decide_match(plan, rest, occurrences, owner_in_scope, arms, span);
        };
        let occurrence = occurrences[column].clone();
        let types = self.types;
        let mut rest_occurrences = occurrences;
        rest_occurrences.remove(column);
        let reference = || {
            let mut base = op(Source::Local(occurrence.reference), span);
            base.mode = UseMode::Borrow;
            base
        };
        if let Type::Box(inner) = &occurrence.ty {
            // A refutable pattern on a box sees through it: test the value the
            // box holds, reached through its (always present) element.
            let zero = self.constant(
                span,
                Constant::Integer("0".into()),
                Type::Primitive(Primitive::U32),
            )?;
            let child = self.element_addr(reference(), zero, Access::Borrow, span)?;
            let local = self.hidden_local(
                "match payload reference",
                self.operand_type(child).expect("typed box content address"),
                span,
            );
            self.emit(
                span,
                InstructionKind::Assign {
                    target: local,
                    value: consume(child),
                    initialize: true,
                },
                None,
            );
            let mut next = rest_occurrences;
            next.insert(
                column,
                MatchOccurrence {
                    reference: local,
                    ty: inner.as_ref().clone(),
                    direct_owner: false,
                },
            );
            return self.decide_match(plan, rows, next, owner_in_scope, arms, span);
        }
        if let Type::Primitive(kind) = occurrence.ty {
            if let Some(domain) = integer_bounds(kind) {
                let has_integer_test = rows.iter().any(|row| {
                    matches!(
                        row.patterns[column],
                        MatchPattern::Range { .. }
                            | MatchPattern::Literal(PatternLiteral::Integer(_))
                    )
                });
                if has_integer_test {
                    let mut boundaries = BTreeSet::from([domain.0, domain.1 + 1]);
                    for row in &rows {
                        if let Some((low, high)) =
                            integer_pattern_interval(row.patterns[column], domain)
                        {
                            boundaries.insert(low);
                            boundaries.insert(high + 1);
                        }
                    }
                    let points: Vec<_> = boundaries.into_iter().collect();
                    let segments: Vec<_> = points
                        .windows(2)
                        .map(|pair| (pair[0], pair[1] - 1))
                        .filter(|(low, high)| low <= high)
                        .collect();
                    let value = self.load_element(reference(), span)?;
                    let mut dispatch = current;
                    for (index, segment) in segments.iter().copied().enumerate() {
                        self.current = Some(dispatch);
                        let matched = self.new_block();
                        if index + 1 < segments.len() {
                            // Segments are adjacent. Each failure edge already
                            // proves the value exceeds the previous segment,
                            // so an upper-bound test selects this segment.
                            let bound = self.constant(
                                span,
                                Constant::Integer(segment.1.to_string()),
                                occurrence.ty.clone(),
                            )?;
                            let condition = self.emit(
                                span,
                                InstructionKind::Binary {
                                    op: BinaryOp::LessEqual,
                                    left: read(value),
                                    right: read(bound),
                                },
                                Some(Type::Primitive(Primitive::Bool)),
                            )?;
                            let failed = self.new_block();
                            let edge = |target| Edge {
                                target,
                                arguments: Vec::new(),
                            };
                            self.finish(
                                dispatch,
                                TerminatorKind::Branch {
                                    condition: read(condition),
                                    then_edge: edge(matched),
                                    else_edge: edge(failed),
                                },
                                Some(span),
                            );
                            dispatch = failed;
                        } else {
                            self.goto(matched, Vec::new(), span);
                        }
                        let passing = rows
                            .iter()
                            .filter_map(|row| {
                                let (low, high) =
                                    integer_pattern_interval(row.patterns[column], domain)?;
                                (low <= segment.0 && high >= segment.1)
                                    .then(|| row.replacing(column, Vec::new()))
                            })
                            .collect();
                        self.current = Some(matched);
                        self.decide_match(
                            plan,
                            passing,
                            rest_occurrences.clone(),
                            owner_in_scope,
                            arms,
                            span,
                        )?;
                    }
                    return Some(());
                }
            }
        }
        match &occurrence.ty {
            Type::Enum(enum_id) => {
                let definition = &types[enum_id.0 as usize];
                let mut present: Vec<u32> = rows
                    .iter()
                    .filter_map(|row| match row.patterns[column] {
                        MatchPattern::Variant { variant, .. } => Some(*variant),
                        _ => None,
                    })
                    .collect();
                present.sort_unstable();
                present.dedup();
                let mut tag_base = reference();
                if occurrence.direct_owner {
                    tag_base.mode = UseMode::Read;
                }
                let tag = self.emit(
                    span,
                    InstructionKind::EnumTag { base: tag_base },
                    Some(Type::Primitive(Primitive::U32)),
                )?;
                let variant_blocks: Vec<(u32, BlockId)> = present
                    .iter()
                    .map(|variant| (*variant, self.new_block()))
                    .collect();
                let default_block =
                    (present.len() < definition.variants.len()).then(|| self.new_block());
                let edge = |target| Edge {
                    target,
                    arguments: Vec::new(),
                };
                self.finish(
                    current,
                    TerminatorKind::Switch {
                        tag: read(tag),
                        ty: *enum_id,
                        targets: variant_blocks
                            .iter()
                            .map(|(variant, block)| (*variant, edge(*block)))
                            .collect(),
                        default: default_block.map(edge),
                    },
                    Some(span),
                );
                for (variant, block) in variant_blocks {
                    self.current = Some(block);
                    let payload = &definition.variants[variant as usize].payload;
                    let needed: Vec<usize> = (0..payload.len())
                        .filter(|field| {
                            rows.iter().any(|row| {
                                matches!(row.patterns[column], MatchPattern::Variant { variant: found, args }
                                    if *found == variant && !irrefutable_pattern(&args[*field]))
                            })
                        })
                        .collect();
                    let mut children = Vec::new();
                    for field in &needed {
                        let child = self.variant_reference(
                            reference(),
                            variant,
                            *field as u32,
                            payload[*field].clone(),
                            span,
                        )?;
                        children.push(MatchOccurrence {
                            reference: child,
                            ty: payload[*field].clone(),
                            direct_owner: false,
                        });
                    }
                    let specialized = rows
                        .iter()
                        .filter_map(|row| {
                            let replacement: Vec<&MatchPattern> = match row.patterns[column] {
                                MatchPattern::Variant {
                                    variant: found,
                                    args,
                                } => {
                                    if *found != variant {
                                        return None;
                                    }
                                    needed.iter().map(|field| &args[*field]).collect()
                                }
                                _ => needed.iter().map(|_| &MATCH_WILDCARD).collect(),
                            };
                            Some(row.replacing(column, replacement))
                        })
                        .collect();
                    let mut next = rest_occurrences.clone();
                    next.splice(column..column, children);
                    // The validator drops the owner on an edge to a variant
                    // that owns no storage.
                    let in_scope = if occurrence.direct_owner {
                        owner_in_scope && payload.iter().any(|ty| self.owns_storage(ty))
                    } else {
                        owner_in_scope
                    };
                    self.decide_match(plan, specialized, next, in_scope, arms, span)?;
                }
                if let Some(block) = default_block {
                    self.current = Some(block);
                    let defaults = rows
                        .iter()
                        .filter(|row| irrefutable_pattern(row.patterns[column]))
                        .map(|row| row.replacing(column, Vec::new()))
                        .collect();
                    self.decide_match(
                        plan,
                        defaults,
                        rest_occurrences,
                        owner_in_scope,
                        arms,
                        span,
                    )?;
                }
            }
            Type::Struct(struct_id) => {
                let definition = &types[struct_id.0 as usize];
                let fields: Vec<Type> = definition.fields.iter().map(|f| f.ty.clone()).collect();
                let needed: Vec<usize> = (0..fields.len())
                    .filter(|field| {
                        rows.iter().any(|row| {
                            matches!(row.patterns[column], MatchPattern::Tuple(args)
                                if !irrefutable_pattern(&args[*field]))
                        })
                    })
                    .collect();
                let mut children = Vec::new();
                for field in &needed {
                    let child = self.field_addr_index(reference(), *field, Access::Borrow, span)?;
                    let local = self.hidden_local(
                        "match payload reference",
                        self.operand_type(child).expect("typed field address"),
                        span,
                    );
                    self.emit(
                        span,
                        InstructionKind::Assign {
                            target: local,
                            value: consume(child),
                            initialize: true,
                        },
                        None,
                    );
                    children.push(MatchOccurrence {
                        reference: local,
                        ty: fields[*field].clone(),
                        direct_owner: false,
                    });
                }
                let specialized = rows
                    .iter()
                    .map(|row| {
                        let replacement: Vec<&MatchPattern> = match row.patterns[column] {
                            MatchPattern::Tuple(args) => {
                                needed.iter().map(|field| &args[*field]).collect()
                            }
                            _ => needed.iter().map(|_| &MATCH_WILDCARD).collect(),
                        };
                        row.replacing(column, replacement)
                    })
                    .collect();
                let mut next = rest_occurrences;
                next.splice(column..column, children);
                self.decide_match(plan, specialized, next, owner_in_scope, arms, span)?;
            }
            Type::Primitive(_) | Type::String => {
                let MatchPattern::Literal(literal) = first.patterns[column] else {
                    unreachable!("a refutable scalar or string pattern is a literal")
                };
                // Test the first row's literal. Rows with that literal (or no
                // test) continue without this column; the others continue on
                // the failing edge, where the value is known to differ.
                let matches = self.literal_test(&occurrence, literal, span)?;
                let then_block = self.new_block();
                let else_block = self.new_block();
                let edge = |target| Edge {
                    target,
                    arguments: Vec::new(),
                };
                self.finish(
                    current,
                    TerminatorKind::Branch {
                        condition: read(matches),
                        then_edge: edge(then_block),
                        else_edge: edge(else_block),
                    },
                    Some(span),
                );
                let passing = rows
                    .iter()
                    .filter(|row| match row.patterns[column] {
                        MatchPattern::Literal(found) => found == literal,
                        pattern => irrefutable_pattern(pattern),
                    })
                    .map(|row| row.replacing(column, Vec::new()))
                    .collect();
                let mut all_occurrences = rest_occurrences.clone();
                all_occurrences.insert(column, occurrence.clone());
                self.current = Some(then_block);
                self.decide_match(plan, passing, rest_occurrences, owner_in_scope, arms, span)?;
                let failing = rows
                    .iter()
                    .filter(|row| {
                        !matches!(row.patterns[column], MatchPattern::Literal(found) if found == literal)
                    })
                    .map(|row| match (row.patterns[column], literal) {
                        // `false` after a failed `true` test is certain.
                        (MatchPattern::Literal(PatternLiteral::Bool(_)), _) => {
                            row.replacing(column, vec![&MATCH_WILDCARD])
                        }
                        _ => row.clone(),
                    })
                    .collect();
                self.current = Some(else_block);
                self.decide_match(plan, failing, all_occurrences, owner_in_scope, arms, span)?;
            }
            _ => unreachable!("checked match column type"),
        }
        Some(())
    }
    /// A `bool` operand: does the value `occurrence` refers to equal `literal`?
    fn literal_test(
        &mut self,
        occurrence: &MatchOccurrence,
        literal: &PatternLiteral,
        span: Span,
    ) -> Option<Operand> {
        let bool_ty = Type::Primitive(Primitive::Bool);
        let mut reference = op(Source::Local(occurrence.reference), span);
        reference.mode = UseMode::Borrow;
        if let PatternLiteral::String(text) = literal {
            let expected = self.constant(span, Constant::String(text.clone()), Type::String)?;
            let expected = self.borrow(expected, Access::Borrow)?;
            reference.mode = UseMode::Read;
            return self.emit(
                span,
                InstructionKind::StringEquals {
                    strings: [reference, read(expected)],
                },
                Some(bool_ty),
            );
        }
        let (constant, ty) = match literal {
            PatternLiteral::Integer(value) => {
                (Constant::Integer(value.clone()), occurrence.ty.clone())
            }
            PatternLiteral::Float(value) => (Constant::Float(value.clone()), occurrence.ty.clone()),
            PatternLiteral::Bool(value) => (Constant::Bool(*value), bool_ty.clone()),
            PatternLiteral::Char(value) => (
                Constant::Integer((*value as u32).to_string()),
                Type::Primitive(Primitive::Char),
            ),
            PatternLiteral::String(_) => unreachable!("handled above"),
        };
        let found = self.load_element(reference, span)?;
        let expected = self.constant(span, constant, ty)?;
        self.emit(
            span,
            InstructionKind::Binary {
                op: BinaryOp::Equal,
                left: read(found),
                right: read(expected),
            },
            Some(bool_ty),
        )
    }
    /// Bind the arm's names at a leaf: copy or lend them out of the matched
    /// place, or move them out of the consuming match's owner.
    fn bind_arm(
        &mut self,
        plan: &MatchPlan,
        pattern: &MatchPattern,
        owner_in_scope: bool,
        span: Span,
    ) -> Option<()> {
        match plan.owner {
            None => {
                let mut reference = op(Source::Local(plan.root), span);
                reference.mode = UseMode::Borrow;
                self.bind_in_place(pattern, reference, &plan.root_ty, span)
            }
            Some(cell) => self.move_out_of(pattern, cell, &plan.root_ty, owner_in_scope, span),
        }
    }
    /// A reference local to payload `field` of `variant`, derived from the
    /// reference `base` (valid on the edge where `variant` is the tag).
    fn variant_reference_operand(
        &mut self,
        mut base: Operand,
        variant: u32,
        field: u32,
        ty: Type,
        span: Span,
    ) -> Option<Operand> {
        base.mode = UseMode::Borrow;
        let loan = LoanId(self.next_loan);
        self.next_loan += 1;
        let mut reference = self.emit(
            span,
            InstructionKind::VariantAddr {
                loan,
                base,
                variant,
                field,
                access: Access::Borrow,
            },
            Some(Type::Reference {
                access: Access::Borrow,
                inner: Box::new(ty),
            }),
        )?;
        reference.mode = UseMode::Borrow;
        Some(reference)
    }
    /// `variant_reference_operand`, held in a hidden reference local so the
    /// decision tree can use it in later blocks.
    pub(super) fn variant_reference(
        &mut self,
        base: Operand,
        variant: u32,
        field: u32,
        ty: Type,
        span: Span,
    ) -> Option<LocalId> {
        let reference = self.variant_reference_operand(base, variant, field, ty, span)?;
        let local = self.hidden_local(
            "match payload reference",
            self.operand_type(reference).expect("typed variant address"),
            span,
        );
        self.emit(
            span,
            InstructionKind::Assign {
                target: local,
                value: consume(reference),
                initialize: true,
            },
            None,
        );
        Some(local)
    }
    /// Bind an in-place match arm: primitives are copied, aggregates are
    /// lent as read-only references into the matched place.
    fn bind_in_place(
        &mut self,
        pattern: &MatchPattern,
        reference: Operand,
        ty: &Type,
        span: Span,
    ) -> Option<()> {
        match pattern {
            MatchPattern::Wildcard | MatchPattern::Literal(_) | MatchPattern::Range { .. } => {}
            MatchPattern::Or(_) => unreachable!("alternatives are expanded before lowering"),
            MatchPattern::Bind(local) => {
                let local = local.expect("lowered match binding");
                let value = if ty.is_scalar() {
                    let loaded = self.load_element(reference, span)?;
                    self.owned(loaded)?
                } else if matches!(ty, Type::Reference { .. }) {
                    // A borrowed reference payload is stored as a pointer in
                    // the matched aggregate. Load that pointer from the
                    // payload cell instead of binding a reference to the
                    // pointer cell itself.
                    consume(self.load_element(reference, span)?)
                } else if matches!(reference.source, Source::Local(_)) {
                    // The matched place itself (a whole-value binding): lend
                    // it again so later arms can still test it.
                    let lent = self.borrow(reference, Access::Borrow)?;
                    consume(lent)
                } else {
                    consume(reference)
                };
                self.emit(
                    span,
                    InstructionKind::Assign {
                        target: local,
                        value,
                        initialize: true,
                    },
                    None,
                );
            }
            MatchPattern::At(local, nested) => {
                self.bind_in_place(&MatchPattern::Bind(*local), reference, ty, span)?;
                self.bind_in_place(nested, reference, ty, span)?;
            }
            MatchPattern::Unbox(_, nested) => {
                let Type::Box(inner) = ty else {
                    unreachable!("checked in-place Box pattern")
                };
                let zero = self.constant(
                    span,
                    Constant::Integer("0".into()),
                    Type::Primitive(Primitive::U32),
                )?;
                let child = self.element_addr(reference, zero, Access::Borrow, span)?;
                self.bind_in_place(nested, child, inner, span)?;
            }
            MatchPattern::Variant { .. } | MatchPattern::Tuple(_) if matches!(ty, Type::Box(_)) => {
                // A pattern on a box binds inside the value it holds.
                let Type::Box(inner) = ty else {
                    unreachable!("checked box pattern")
                };
                let zero = self.constant(
                    span,
                    Constant::Integer("0".into()),
                    Type::Primitive(Primitive::U32),
                )?;
                let child = self.element_addr(reference, zero, Access::Borrow, span)?;
                self.bind_in_place(pattern, child, inner, span)?;
            }
            MatchPattern::Variant { variant, args } => {
                let Type::Enum(id) = ty else {
                    unreachable!("checked variant pattern")
                };
                let payload = &self.types[id.0 as usize].variants[*variant as usize].payload;
                for (field, arg) in args.iter().enumerate() {
                    if ignores_value(arg) {
                        continue;
                    }
                    let child = self.variant_reference_operand(
                        reference,
                        *variant,
                        field as u32,
                        payload[field].clone(),
                        span,
                    )?;
                    self.bind_in_place(arg, child, &payload[field], span)?;
                }
            }
            MatchPattern::Tuple(args) => {
                let Type::Struct(id) = ty else {
                    unreachable!("checked tuple pattern")
                };
                let fields = &self.types[id.0 as usize].fields;
                for (field, arg) in args.iter().enumerate() {
                    if ignores_value(arg) {
                        continue;
                    }
                    let field_ty = fields[field].ty.clone();
                    let child = self.field_addr_index(reference, field, Access::Borrow, span)?;
                    self.bind_in_place(arg, child, &field_ty, span)?;
                }
            }
        }
        Some(())
    }
    /// Bind a consuming match arm out of the owner local `cell`: bound
    /// payloads move into their binding locals and every other owned part is
    /// released. The last extraction from a value consumes it. `in_scope` is
    /// false when the validator already dropped `cell` because its variant
    /// owns no storage, so there is nothing to end.
    fn move_out_of(
        &mut self,
        pattern: &MatchPattern,
        cell: LocalId,
        ty: &Type,
        in_scope: bool,
        span: Span,
    ) -> Option<()> {
        let types = self.types;
        match pattern {
            MatchPattern::Or(_) => unreachable!("alternatives are expanded before lowering"),
            MatchPattern::Wildcard | MatchPattern::Literal(_) | MatchPattern::Range { .. } => {
                if in_scope {
                    self.release_owned(cell, ty, span);
                }
            }
            MatchPattern::Bind(local) => {
                let local = local.expect("lowered match binding");
                self.bind_local(local, consume(op(Source::Local(cell), span)), span);
            }
            MatchPattern::At(local, nested) => {
                let local = local.expect("lowered `@` match binding");
                self.emit(
                    span,
                    InstructionKind::Assign {
                        target: local,
                        value: read(op(Source::Local(cell), span)),
                        initialize: true,
                    },
                    None,
                );
                self.move_out_of(nested, cell, ty, in_scope, span)?;
            }
            MatchPattern::Unbox(option, nested) => {
                let Type::Box(inner) = ty else {
                    unreachable!("checked consuming Box pattern")
                };
                let scope_start = self.owned_locals.len();
                let value =
                    self.take_box_local_value(cell, option.clone(), inner.as_ref().clone(), span)?;
                let payload =
                    self.hidden_local("unboxed match payload", inner.as_ref().clone(), span);
                self.initialize_local(payload, consume(value), span);
                self.move_out_of(nested, payload, inner, true, span)?;
                self.emit(span, InstructionKind::EndListLocal { local: cell }, None);
                self.owned_locals.retain(|local| *local != payload);
                self.end_owned_locals(scope_start, span);
                self.owned_locals.truncate(scope_start);
            }
            MatchPattern::Variant { variant, args } => {
                let Type::Enum(id) = ty else {
                    unreachable!("checked variant pattern")
                };
                let payload = &types[id.0 as usize].variants[*variant as usize].payload;
                // If every owned field is ignored, keep those fields in the
                // parent until its type-directed release. This lets recursive
                // Box payloads use the iterative release walk directly.
                let recursive_box_payload = payload.iter().any(|field| {
                    matches!(field, Type::Box(inner) if matches!(inner.as_ref(), Type::Enum(child) if child == id))
                });
                if recursive_box_payload
                    && in_scope
                    && args.iter().enumerate().all(|(field, arg)| {
                        !self.owns_storage(&payload[field]) || ignores_value(arg)
                    })
                {
                    let mut children = Vec::new();
                    for (field, arg) in args.iter().enumerate() {
                        if ignores_value(arg) || self.owns_storage(&payload[field]) {
                            continue;
                        }
                        let extracted = self.emit(
                            span,
                            InstructionKind::VariantExtract {
                                base: read(op(Source::Local(cell), span)),
                                variant: *variant,
                                field: field as u32,
                            },
                            Some(payload[field].clone()),
                        )?;
                        self.bind_extracted(arg, extracted, &payload[field], span, &mut children);
                    }
                    self.release_owned(cell, ty, span);
                    for (arg, child, child_ty) in children {
                        self.move_out_of(arg, child, &child_ty, true, span)?;
                    }
                    return Some(());
                }
                // Unbound owned payloads are extracted too: a consuming
                // extraction clears the whole cell, so each must be released
                // through its own local.
                let needed: Vec<usize> = (0..args.len())
                    .filter(|field| {
                        !ignores_value(&args[*field]) || self.owns_storage(&payload[*field])
                    })
                    .collect();
                let mut children = Vec::new();
                for (position, field) in needed.iter().enumerate() {
                    let mut base = op(Source::Local(cell), span);
                    base.mode = if position + 1 == needed.len() {
                        UseMode::Consume
                    } else {
                        UseMode::Read
                    };
                    let extracted = self.emit(
                        span,
                        InstructionKind::VariantExtract {
                            base,
                            variant: *variant,
                            field: *field as u32,
                        },
                        Some(payload[*field].clone()),
                    )?;
                    self.bind_extracted(
                        &args[*field],
                        extracted,
                        &payload[*field],
                        span,
                        &mut children,
                    );
                }
                if needed.is_empty() && in_scope {
                    self.release_owned(cell, ty, span);
                }
                for (arg, child, child_ty) in children {
                    self.move_out_of(arg, child, &child_ty, true, span)?;
                }
            }
            MatchPattern::Tuple(args) => {
                let Type::Struct(id) = ty else {
                    unreachable!("checked tuple pattern")
                };
                let fields: Vec<Type> = types[id.0 as usize]
                    .fields
                    .iter()
                    .map(|field| field.ty.clone())
                    .collect();
                if args.iter().all(ignores_value) {
                    if in_scope {
                        self.release_owned(cell, ty, span);
                    }
                    return Some(());
                }
                // A tuple that owns Strings is destructured by extracting
                // every field in order, each straight into its local.
                let mut children = Vec::new();
                for (field, field_ty) in fields.iter().enumerate() {
                    let mut base = op(Source::Local(cell), span);
                    base.mode = if field + 1 == fields.len() {
                        UseMode::Consume
                    } else {
                        UseMode::Read
                    };
                    let extracted = self.emit(
                        span,
                        InstructionKind::Extract {
                            base,
                            field: field as u32,
                        },
                        Some(field_ty.clone()),
                    )?;
                    self.bind_extracted(&args[field], extracted, field_ty, span, &mut children);
                }
                for (arg, child, child_ty) in children {
                    self.move_out_of(arg, child, &child_ty, true, span)?;
                }
            }
        }
        Some(())
    }
    /// Initialize an arm's binding local. The arm body registers the local's
    /// cleanup once, however many leaves reach the arm.
    pub(super) fn bind_local(&mut self, local: LocalId, value: Operand, span: Span) {
        self.emit(
            span,
            InstructionKind::Assign {
                target: local,
                value,
                initialize: true,
            },
            None,
        );
    }
    /// Put an extracted payload into its local: the binding itself, or a
    /// hidden local that still has sub-patterns or owned parts to settle.
    fn bind_extracted<'p>(
        &mut self,
        pattern: &'p MatchPattern,
        extracted: Operand,
        ty: &Type,
        span: Span,
        children: &mut Vec<(&'p MatchPattern, LocalId, Type)>,
    ) {
        match pattern {
            MatchPattern::Bind(local) => {
                let local = local.expect("lowered match binding");
                self.bind_local(local, consume(extracted), span);
            }
            _ => {
                // The ownership validator recognizes the discard kind: an
                // ignored heap `Ok` payload of a `string ! E` is not an
                // accepted immediate consuming match.
                let (name, kind) = if ignores_value(pattern) {
                    ("discarded match payload", LocalKind::DiscardedMatchPayload)
                } else {
                    ("match payload", LocalKind::Ordinary)
                };
                let child = self.hidden_local_of_kind(name, ty.clone(), span, kind);
                self.bind_local(child, consume(extracted), span);
                children.push((pattern, child, ty.clone()));
            }
        }
    }
}
