//! Integer progression lowering for explicit steps and reverse traversal.
use super::*;

impl Builder<'_> {
    fn range_cast(&mut self, span: Span, value: Operand, ty: Type) -> Option<Operand> {
        let source = primitive_type(&self.operand_type(value)?)?;
        let target = primitive_type(&ty)?;
        if source == target {
            return Some(value);
        }
        self.emit(
            span,
            InstructionKind::Cast {
                value: read(value),
                source,
                target,
            },
            Some(ty),
        )
    }

    fn range_op(
        &mut self,
        span: Span,
        op: BinaryOp,
        left: Operand,
        right: Operand,
        ty: &Type,
    ) -> Option<Operand> {
        self.emit(
            span,
            InstructionKind::Binary {
                op,
                left: read(left),
                right: read(right),
            },
            Some(ty.clone()),
        )
    }

    pub(super) fn lower_progression(
        &mut self,
        statement: &Statement,
        first: Operand,
        last: Operand,
        inclusive: bool,
        body: &Block,
    ) -> Option<()> {
        use memobits_core::CoreOperation;
        let (step, reversed) = match &statement.kind {
            StatementKind::RangeLoop { step, reversed, .. }
            | StatementKind::ForEach { step, reversed, .. } => (step, *reversed),
            _ => unreachable!("expected an integer loop"),
        };
        let span = statement.span;
        let boolean = Type::Primitive(Primitive::Bool);
        let wide = Type::Primitive(Primitive::U64);
        let ty = self.operand_type(first)?;
        let stride = if let Some(step) = step {
            let stride = self.range_operand(step)?;
            let zero = self.constant(step.span, Constant::Integer("0".into()), ty.clone())?;
            let valid = self.range_op(step.span, BinaryOp::Greater, stride, zero, &boolean)?;
            self.emit(
                step.span,
                InstructionKind::Assert {
                    condition: read(valid),
                },
                None,
            );
            stride
        } else {
            self.constant(span, Constant::Integer("1".into()), ty.clone())?
        };
        let compare = if inclusive {
            BinaryOp::LessEqual
        } else {
            BinaryOp::Less
        };
        let ordered = self.range_op(span, compare, first, last, &boolean)?;
        let live = self.hidden_local("range remaining", boolean.clone(), span);
        self.initialize_local(live, consume(ordered), span);

        // Unsigned subtraction modulo 2^64 gives the exact distance for
        // ordered signed endpoints too. Track the number of advances, so
        // even a full inclusive u64 range fits. Empty ranges skip the body.
        let add = BinaryOp::Core(CoreOperation::WRAPPING_ADD);
        let sub = BinaryOp::Core(CoreOperation::WRAPPING_SUB);
        let low = self.range_cast(span, first, wide.clone())?;
        let high = self.range_cast(span, last, wide.clone())?;
        let step = self.range_cast(span, stride, wide.clone())?;
        let one = self.constant(span, Constant::Integer("1".into()), wide.clone())?;
        let zero = self.constant(span, Constant::Integer("0".into()), wide.clone())?;
        let distance = self.range_op(span, sub, high, low, &wide)?;
        let distance = if inclusive {
            distance
        } else {
            self.range_op(span, sub, distance, one, &wide)?
        };
        let count = self.range_op(span, BinaryOp::Divide, distance, step, &wide)?;
        let advances = self.hidden_local("range advances", wide.clone(), span);
        let initial = if reversed {
            // The product is bounded by distance, including on the empty path.
            let offset = self.range_op(span, BinaryOp::Multiply, count, step, &wide)?;
            self.range_op(span, add, low, offset, &wide)?
        } else {
            low
        };
        let cursor = self.hidden_local("range cursor", wide.clone(), span);
        self.initialize_local(cursor, consume(initial), span);
        self.initialize_local(advances, consume(count), span);
        let header = self.new_block();
        let entry = self.new_block();
        let exit = self.new_block();
        self.goto(header, Vec::new(), span);
        self.current = Some(header);
        let more = self.capture(op(Source::Local(live), span))?;
        self.finish(
            header,
            TerminatorKind::Branch {
                condition: read(more),
                then_edge: Edge {
                    target: entry,
                    arguments: Vec::new(),
                },
                else_edge: Edge {
                    target: exit,
                    arguments: Vec::new(),
                },
            },
            Some(span),
        );
        self.current = Some(entry);
        let position = self.capture(op(Source::Local(cursor), span))?;
        let element = self.range_cast(span, position, ty)?;
        let direction = if reversed { sub } else { add };
        let next = self.range_op(span, direction, position, step, &wide)?;
        self.initialize_local(self.local(statement), consume(element), span);
        let remaining = self.capture(op(Source::Local(advances), span))?;
        let again = self.range_op(span, BinaryOp::Greater, remaining, zero, &boolean)?;
        let left = self.range_op(span, sub, remaining, one, &wide)?;
        self.replace_local(cursor, consume(next), span, span);
        self.replace_local(advances, consume(left), span, span);
        self.replace_local(live, consume(again), span, span);
        self.lower_loop_body(body, header, exit, None);
        self.current = Some(exit);
        Some(())
    }

    pub(super) fn range_operand(&mut self, expression: &Expr) -> Option<Operand> {
        let value = self.lower_expr(expression)?;
        let scalar = self.scalar(value)?;
        self.owned(scalar)
    }

    /// Snapshot both bounds without moving a named range or retaining its loan.
    pub(super) fn snapshot_bounds(
        &mut self,
        items: &Expr,
        item_ty: Type,
    ) -> Option<(Operand, Operand)> {
        let span = items.span;
        let receiver = if matches!(
            items.kind,
            ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::Index { .. }
        ) {
            self.lower_read_receiver(items)?
        } else {
            let value = self.lower_expr(items)?;
            let owner = self.hidden_local("range value", item_ty, span);
            self.initialize_local(owner, consume(value), span);
            op(Source::Local(owner), span)
        };
        let mut bound = |slot| {
            let address = self.field_addr_slot(receiver, slot, Access::Borrow, span)?;
            let value = self.scalar(address)?;
            self.owned(value)
        };
        let first = bound(0)?;
        let last = bound(1)?;

        Some((first, last))
    }

    pub(super) fn lower_membership(
        &mut self,
        left: &Expr,
        right: &Expr,
        span: Span,
    ) -> Option<Operand> {
        let value = self.range_operand(left)?;
        let Some(ty) = self.ty(right) else {
            return self.lower_expr(right);
        };
        let receiver = match &ty {
            Type::Reference { inner, .. } => inner.as_ref(),
            other => other,
        };
        if self.box_depth(right) > 0 || matches!(receiver, Type::Array { .. } | Type::List(_)) {
            // The needle was captured before evaluating the container.
            let start = self.owned_locals.len();
            let result = self.lower_read_receiver(right).and_then(|source| {
                self.emit(
                    span,
                    InstructionKind::CollectionSearch {
                        source: read(source),
                        value: read(value),
                        return_index: false,
                    },
                    Some(Type::Primitive(Primitive::Bool)),
                )
            });
            if result.is_some() {
                self.end_owned_locals(start, span);
            }
            self.owned_locals.truncate(start);
            return result;
        }
        let Type::Struct(id) = receiver else {
            return None;
        };
        let inclusive = self.types[id.0 as usize].range_inclusive?;
        let (start, end) = match &right.kind {
            ExprKind::Binary {
                left,
                right,
                operator,
            } if matches!(operator.as_str(), ".." | "..=") => {
                (self.range_operand(left)?, self.range_operand(right)?)
            }
            _ => self.snapshot_bounds(right, ty)?,
        };
        let boolean = Type::Primitive(Primitive::Bool);
        let lower = self.emit(
            span,
            InstructionKind::Binary {
                op: BinaryOp::LessEqual,
                left: read(start),
                right: read(value),
            },
            Some(boolean.clone()),
        )?;
        let upper_block = self.new_block();
        let join = self.new_block();
        let result = self.new_value(boolean.clone());
        self.function.blocks[join.0 as usize]
            .parameters
            .push(result);
        let no = self.constant(span, Constant::Bool(false), boolean.clone())?;
        self.finish(
            self.current?,
            TerminatorKind::Branch {
                condition: read(lower),
                then_edge: Edge {
                    target: upper_block,
                    arguments: vec![],
                },
                else_edge: Edge {
                    target: join,
                    arguments: vec![consume(no)],
                },
            },
            Some(span),
        );
        self.current = Some(upper_block);
        let upper = self.emit(
            span,
            InstructionKind::Binary {
                op: if inclusive {
                    BinaryOp::LessEqual
                } else {
                    BinaryOp::Less
                },
                left: read(value),
                right: read(end),
            },
            Some(boolean),
        )?;
        self.join(join, upper, span);
        self.current = Some(join);
        Some(op(Source::Value(result), span))
    }
}
