//! Lowering of direct, selected receiver and indirect calls: argument staging
//! and owned-temporary cleanup.
use super::*;

impl Builder<'_> {
    pub(super) fn lower_call(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        arguments: &[Expr],
    ) -> Option<Operand> {
        let callee_ty = self.ty(callee).expect("checked callee");
        // A `borrow fn` / `share fn` parameter is called through its reference.
        let through_reference = matches!(callee_ty, Type::Reference { .. });
        let (signature, wrapped) = self
            .function_signature_of(&callee_ty)
            .expect("checked function");
        let callee = match (&callee.kind, self.paths_function(callee)) {
            // A named function is called directly, not through its value.
            (ExprKind::Path(_), Some(id)) => op(Source::Function(id), callee.span),
            _ if wrapped && !through_reference => {
                // An owned function value: read its callable word in place.
                let place =
                    if matches!(callee.kind, ExprKind::Index { .. } | ExprKind::Field { .. }) {
                        self.lower_read_receiver(callee)?
                    } else {
                        let value = self.lower_expr(callee)?;
                        let value = self.stage_fresh_call(value, &callee_ty, callee.span);
                        let value = if matches!(value.source, Source::Value(_)) {
                            let staged =
                                self.hidden_local("function value", callee_ty.clone(), callee.span);
                            self.initialize_local(staged, consume(value), callee.span);
                            op(Source::Local(staged), callee.span)
                        } else {
                            value
                        };
                        self.borrow(value, Access::Borrow)?
                    };
                let word = self.field_addr_index(place, 0, Access::Borrow, callee.span)?;
                self.scalar(word)?
            }
            _ if wrapped => {
                let place = self.lower_expr(callee)?;
                let word = self.field_addr_index(place, 0, Access::Borrow, callee.span)?;
                self.scalar(word)?
            }
            _ => self.lower_expr(callee)?,
        };
        let callee = if through_reference && !wrapped {
            self.scalar(callee)?
        } else {
            callee
        };
        let callee = self.capture(callee)?;
        let scope_start = self.owned_locals.len();
        let result = (|| {
            let order = match &expr.kind {
                ExprKind::Call { argument_order, .. } => argument_order.as_slice(),
                _ => &[],
            };
            let args = if order.is_empty() {
                let mut args = Vec::new();
                for (index, (argument, parameter)) in
                    arguments.iter().zip(&signature.parameters).enumerate()
                {
                    args.push(self.lower_call_argument(
                        argument,
                        parameter,
                        true,
                        index + 1 < arguments.len(),
                    )?);
                }
                args
            } else {
                let mut args = vec![None; arguments.len()];
                for (position, &index) in order.iter().enumerate() {
                    let value = self.lower_call_argument(
                        &arguments[index],
                        &signature.parameters[index],
                        true,
                        position + 1 < order.len(),
                    )?;
                    args[index] = Some(value);
                }
                args.into_iter().collect::<Option<Vec<_>>>()?
            };
            self.emit(
                expr.span,
                InstructionKind::Call {
                    callee: read(callee),
                    arguments: args,
                },
                self.ty(expr),
            )
        })();
        if result.is_some() {
            self.end_owned_locals(scope_start, expr.span);
        }
        self.owned_locals.truncate(scope_start);
        result
    }

    /// The function a path expression names, if it names one directly.
    fn paths_function(&self, expr: &Expr) -> Option<memobits_ir::FunctionId> {
        match self.paths.get(
            &self
                .expression_ids
                .get(&(expr as *const Expr as usize))
                .copied()?,
        )? {
            PathTarget::Function(id) => Some(*id),
            PathTarget::Local(_) | PathTarget::Const(_) => None,
        }
    }

    /// Lower one ordinary call argument (never a method receiver) against its
    /// parameter. Owned Strings, Lists and String-owning aggregates are moved
    /// in (temporaries staged in hidden owner locals), borrow and share
    /// parameters take an explicit reference conversion.
    pub(super) fn lower_call_argument(
        &mut self,
        argument: &Expr,
        parameter: &memobits_ir::ParameterType,
        direct: bool,
        has_later_argument: bool,
    ) -> Option<Operand> {
        // Lend the wrapper in place. Loading it would copy the closure owner.
        if parameter.access == Access::Borrow
            && self.closure_wrapper(&parameter.ty).is_some()
            && matches!(
                argument.kind,
                ExprKind::Index { .. } | ExprKind::Field { .. }
            )
        {
            let (root, projections) = self.lower_place(argument)?;
            return self.place_reference(root, &projections, Access::Borrow, argument.span);
        }
        let direct_string = direct && parameter.ty == Type::String;
        let direct_list = direct && matches!(parameter.ty, Type::List(_) | Type::Box(_));
        let direct_aggregate_lend = direct
            && matches!(parameter.access, Access::Borrow | Access::Share)
            && matches!(
                parameter.ty,
                Type::Box(_) | Type::Struct(_) | Type::Enum(_) | Type::Array { .. }
            );
        let direct_owned_string_aggregate = direct
            && parameter.access == Access::Owned
            && (self.is_string_transport_owner(&parameter.ty)
                || matches!(parameter.ty, Type::Enum(_) | Type::Array { .. })
                    && self.is_string_owner_struct(&parameter.ty));
        let temporary_receiver = match &argument.kind {
            // A literal lent to a `borrow string` parameter is held in a hidden owner.
            ExprKind::StringLiteral(_) if direct_string && parameter.access == Access::Borrow => {
                Some(argument)
            }
            ExprKind::Call { .. } | ExprKind::Interpolation(_)
                if (direct_string || direct_list) && parameter.access == Access::Owned =>
            {
                Some(argument)
            }
            ExprKind::Call {
                callee: conversion, ..
            } if (direct_string || direct_list || direct_aggregate_lend)
                && matches!(parameter.access, Access::Borrow | Access::Share) =>
            {
                let ref_access = self
                    .expressions
                    .get(&self.id(argument))
                    .and_then(|fact| fact.builtin_method)
                    .and_then(|method| match method {
                        BuiltinMethod::Reference(access) => Some(access),
                        _ => None,
                    });
                match &conversion.kind {
                    ExprKind::Field { base, .. }
                        if ((ref_access == Some(Access::Borrow)
                            && parameter.access == Access::Borrow)
                            || ref_access == Some(Access::Share))
                            && matches!(
                                base.kind,
                                ExprKind::Call { .. }
                                    | ExprKind::Interpolation(_)
                                    | ExprKind::StringLiteral(_)
                                    | ExprKind::If { .. }
                                    | ExprKind::Match { .. }
                                    | ExprKind::Block(_)
                                    | ExprKind::Struct { .. }
                                    | ExprKind::Tuple(_)
                                    | ExprKind::Array(_)
                                    | ExprKind::RepeatArray { .. }
                            ) =>
                    {
                        Some(base.as_ref())
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let value = if let Some(base) = temporary_receiver {
            if direct_aggregate_lend {
                let value = self.lower_expr(base)?;
                if matches!(value.source, Source::Local(_)) {
                    value
                } else {
                    let owner = self.hidden_local(
                        "temporary reference argument",
                        parameter.ty.clone(),
                        base.span,
                    );
                    self.initialize_local(owner, consume(value), base.span);
                    op(Source::Local(owner), base.span)
                }
            } else {
                let value = self.lower_with_temporary_owner(base)?;
                if parameter.access != Access::Owned && !matches!(value.source, Source::Local(_)) {
                    let owner = self.hidden_local(
                        "temporary reference argument",
                        parameter.ty.clone(),
                        base.span,
                    );
                    self.initialize_local(owner, consume(value), base.span);
                    op(Source::Local(owner), base.span)
                } else {
                    value
                }
            }
        } else {
            self.lower_expr(argument)?
        };
        let value = if parameter.access != Access::Owned {
            // A function value (a name, a literal, a closure) is lent from a
            // local: stage a temporary one in a hidden local first.
            let value = if self.operand_type(value).is_some_and(|ty| {
                matches!(ty, Type::Function(_)) || self.closure_wrapper(&ty).is_some()
            }) && !matches!(value.source, Source::Local(_))
            {
                let ty = self.operand_type(value)?;
                let staged = self.hidden_local("function argument", ty, argument.span);
                let owned = self.owned(value)?;
                self.initialize_local(staged, owned, argument.span);
                op(Source::Local(staged), argument.span)
            } else {
                value
            };
            // Keep the original pointee and loan.
            let mut reference = self.borrow(value, parameter.access)?;
            reference.mode = access_mode(parameter.access);
            reference
        } else if direct_string || direct_list || direct_owned_string_aggregate {
            let owned = self.owned_to(value, &parameter.ty)?;
            // An owner temporary (literal or call result) is staged in
            // a hidden local first, like tuple and array elements, so
            // the callee receives a named, exactly-cleaned owner.
            let must_stage_owned_aggregate_temporary =
                direct_owned_string_aggregate && matches!(owned.source, Source::Value(_));
            let must_stage_before_later_argument = has_later_argument
                && temporary_receiver.is_none()
                && matches!(owned.source, Source::Local(_));
            let empty_list =
                direct_list && matches!(&argument.kind, ExprKind::Array(items) if items.is_empty());
            if empty_list
                || must_stage_owned_aggregate_temporary
                || must_stage_before_later_argument
            {
                // Give an owned temporary a local descriptor
                // before transfer. This also keeps ownership
                // available for cleanup if a later argument exits.
                let staged =
                    self.hidden_local("owned call argument", parameter.ty.clone(), argument.span);
                self.function.locals[staged.0 as usize].mutable = false;
                self.initialize_local(staged, owned, argument.span);
                consume(op(Source::Local(staged), argument.span))
            } else {
                owned
            }
        } else {
            self.owned_captured(value, &parameter.ty)?
        };
        Some(value)
    }

    pub(super) fn lower_selected_call(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        arguments: &[Expr],
    ) -> Option<Operand> {
        let selected = self.selected_calls[&self.id(expr)].clone();
        let ExprKind::Field { base, .. } = &callee.kind else {
            unreachable!("selected call has a receiver method callee")
        };
        let scope_start = self.owned_locals.len();
        let result = (|| {
            let receiver_parameter = &selected.signature.parameters[0];
            let boxed = self.box_depth(base);
            let receiver_arg = if receiver_parameter.access != Access::Owned
                && (boxed > 0
                    || matches!(base.kind, ExprKind::Index { .. } | ExprKind::Field { .. }))
            {
                // A projected receiver (`t.first.read()`, `xs[0].m()`) is
                // addressed in place, never loaded as a whole aggregate. A
                // boxed receiver is addressed through the box.
                let (root, mut projections) = if matches!(
                    base.kind,
                    ExprKind::Path(_) | ExprKind::Index { .. } | ExprKind::Field { .. }
                ) {
                    self.lower_place(base)?
                } else {
                    let value = self.lower_expr(base)?;
                    let ty = self.operand_type(value)?;
                    let owner = self.hidden_local("temporary boxed receiver", ty, base.span);
                    self.initialize_local(owner, consume(value), base.span);
                    (op(Source::Local(owner), base.span), Vec::new())
                };
                for _ in 0..boxed {
                    projections.push(Projection::Deref);
                }
                let mut reference =
                    self.address_chain(root, &projections, receiver_parameter.access, base.span)?;
                reference.mode = access_mode(receiver_parameter.access);
                reference
            } else {
                let mut receiver = self.lower_expr(base)?;
                if boxed == 0
                    && (self.is_string_owner_struct(&receiver_parameter.ty)
                        || (receiver_parameter.access == Access::Share
                            && matches!(receiver_parameter.ty, Type::Struct(_) | Type::Enum(_))))
                    && matches!(receiver.source, Source::Value(_))
                    && self.operand_type(receiver) == Some(receiver_parameter.ty.clone())
                {
                    // The owner must remain live while later arguments run.
                    // Staging it also gives borrowed and owned receivers the
                    // whole local required by heap-ownership validation.
                    let owner = self.hidden_local(
                        "temporary method receiver",
                        receiver_parameter.ty.clone(),
                        base.span,
                    );
                    self.initialize_local(owner, consume(receiver), base.span);
                    receiver = op(Source::Local(owner), base.span);
                }
                if boxed > 0 {
                    // A by-value method on a box consumes it.
                    let option_ty = self.match_unboxes[&self.id(expr)].clone();
                    let Some(Type::Box(inner)) = self.operand_type(receiver) else {
                        unreachable!("checked boxed receiver")
                    };
                    receiver = self.take_box_value(receiver, option_ty, *inner, base.span)?;
                }
                self.prepare_selected_receiver(receiver, receiver_parameter)?
            };
            self.emit_selected_call_with_receiver_arg(
                expr,
                receiver_arg,
                &selected,
                arguments,
                self.ty(expr),
            )
        })();
        if result.is_some() {
            self.end_owned_locals(scope_start, expr.span);
        }
        self.owned_locals.truncate(scope_start);
        result
    }

    pub(super) fn lower_selected_call_on_operand(
        &mut self,
        expr: &Expr,
        mut receiver: Operand,
        selected: &SelectedCall,
        arguments: &[Expr],
    ) -> Option<Operand> {
        let scope_start = self.owned_locals.len();
        let result = (|| {
            let receiver_parameter = &selected.signature.parameters[0];
            if let Some(option_ty) = self.match_unboxes.get(&self.id(expr)).cloned() {
                if let Some(Type::Box(inner)) = self.operand_type(receiver) {
                    receiver = self.take_box_value(receiver, option_ty, *inner, expr.span)?;
                }
            }
            let receiver_arg = self.prepare_selected_receiver(receiver, receiver_parameter)?;
            let call_result_ty = Some(selected.signature.result.as_ref().clone());
            self.emit_selected_call_with_receiver_arg(
                expr,
                receiver_arg,
                selected,
                arguments,
                call_result_ty,
            )
        })();
        if result.is_some() {
            self.end_owned_locals(scope_start, expr.span);
        }
        self.owned_locals.truncate(scope_start);
        result
    }

    fn prepare_selected_receiver(
        &mut self,
        mut receiver: Operand,
        receiver_parameter: &memobits_ir::ParameterType,
    ) -> Option<Operand> {
        if receiver_parameter.access == Access::Owned
            && self.is_string_owner_struct(&receiver_parameter.ty)
            && matches!(receiver.source, Source::Local(_))
        {
            // Preserve a named String-owning receiver as a direct
            // local move. Capturing it into an SSA value would lose
            // the whole-owner binding required by validation.
            receiver.mode = UseMode::Consume;
            Some(receiver)
        } else {
            self.lower_selected_argument(receiver, receiver_parameter)
        }
    }

    fn emit_selected_call_with_receiver_arg(
        &mut self,
        expr: &Expr,
        receiver_arg: Operand,
        selected: &SelectedCall,
        arguments: &[Expr],
        result_ty: Option<Type>,
    ) -> Option<Operand> {
        let mut values = Vec::with_capacity(arguments.len() + 1);
        values.push(receiver_arg);
        for (index, (argument, parameter)) in arguments
            .iter()
            .zip(selected.signature.parameters.iter().skip(1))
            .enumerate()
        {
            values.push(self.lower_call_argument(
                argument,
                parameter,
                true,
                index + 1 < arguments.len(),
            )?);
        }
        self.emit(
            expr.span,
            InstructionKind::Call {
                callee: read(op(Source::Function(selected.function), expr.span)),
                arguments: values,
            },
            result_ty,
        )
    }
    pub(super) fn lower_selected_operator(
        &mut self,
        expr: &Expr,
        left: &Expr,
        right: &Expr,
    ) -> Option<Operand> {
        let selected = self.selected_operators[&self.id(expr)].clone();
        let negate_result = self.negated_operators.contains(&self.id(expr));
        let scope_start = self.owned_locals.len();
        let result = (|| {
            let lhs = self.lower_expr(left)?;
            let lhs = self.lower_selected_argument(lhs, &selected.signature.parameters[0])?;
            let rhs = self.lower_expr(right)?;
            let rhs = self.lower_selected_argument(rhs, &selected.signature.parameters[1])?;
            let call = self.emit(
                expr.span,
                InstructionKind::Call {
                    callee: read(op(Source::Function(selected.function), expr.span)),
                    arguments: vec![lhs, rhs],
                },
                self.ty(expr),
            )?;
            if negate_result {
                self.emit(
                    expr.span,
                    InstructionKind::Unary {
                        op: UnaryOp::Not,
                        operand: read(call),
                    },
                    self.ty(expr),
                )
            } else {
                Some(call)
            }
        })();
        if result.is_some() {
            self.end_owned_locals(scope_start, expr.span);
        }
        self.owned_locals.truncate(scope_start);
        result
    }

    pub(super) fn lower_selected_unary_operator(
        &mut self,
        expr: &Expr,
        operand: &Expr,
    ) -> Option<Operand> {
        let selected = self.selected_operators[&self.id(expr)].clone();
        let scope_start = self.owned_locals.len();
        let result = (|| {
            let value = self.lower_expr(operand)?;
            let value = self.lower_selected_argument(value, &selected.signature.parameters[0])?;
            self.emit(
                expr.span,
                InstructionKind::Call {
                    callee: read(op(Source::Function(selected.function), expr.span)),
                    arguments: vec![value],
                },
                self.ty(expr),
            )
        })();
        if result.is_some() {
            self.end_owned_locals(scope_start, expr.span);
        }
        self.owned_locals.truncate(scope_start);
        result
    }

    pub(super) fn lower_selected_argument(
        &mut self,
        value: Operand,
        parameter: &memobits_ir::ParameterType,
    ) -> Option<Operand> {
        if parameter.access != Access::Owned {
            let mut reference = self.borrow(value, parameter.access)?;
            reference.mode = access_mode(parameter.access);
            Some(reference)
        } else {
            self.owned_captured(value, &parameter.ty)
        }
    }
}
