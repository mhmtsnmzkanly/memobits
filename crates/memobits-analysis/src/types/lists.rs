//! Type checking for the supported primitive List surface.
use super::facts::BuiltinMethod;
use super::{is_scalar, read_type, Checker, IrAccess, ResolvedArgument, Ty, BOOL, UNIT};
use memobits_syntax::{Expr, ExprKind};

pub(super) fn temporary_root(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Index { base, .. } | ExprKind::Field { base, .. } => temporary_root(base),
        ExprKind::Call { .. }
        | ExprKind::Struct { .. }
        | ExprKind::Tuple(_)
        | ExprKind::Array(_)
        | ExprKind::RepeatArray { .. }
        | ExprKind::If { .. }
        | ExprKind::Match { .. }
        | ExprKind::Block(_) => true,
        _ => false,
    }
}

impl Checker {
    // Scalar reads cannot lend the temporary beyond the call.
    pub(super) fn list_scalar_read_receiver(&self, base: &Expr) -> bool {
        matches!(base.kind, ExprKind::Block(_) | ExprKind::Call { .. })
            || self.list_read_receiver(base)
    }

    pub(super) fn list_read_receiver(&self, base: &Expr) -> bool {
        match &base.kind {
            ExprKind::Path(path) => path.len() == 1,
            ExprKind::Call { callee, .. } => self.direct_callee(callee),
            // An element of an outer List or array, or a field: a place rooted
            // at a local.
            ExprKind::Index { .. } | ExprKind::Field { .. } => {
                matches!(super::place_root(base), Some(path) if path.len() == 1)
                    || temporary_root(base)
            }
            _ => false,
        }
    }

    pub(super) fn list_capacity(
        &mut self,
        expr: &Expr,
        base: &Expr,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
    ) -> Ty {
        self.allow_array_value(base);
        let receiver = receiver_hint
            .map(|ty| self.checked_builtin_receiver(base, ty, true))
            .unwrap_or_else(|| self.builtin_receiver(base, true));
        if !matches!(receiver, Ty::List(_)) {
            self.error(
                17,
                base.span,
                "capacity() requires a whole List local or a List call or block result",
            );
            return Ty::Error;
        }
        if !self.list_scalar_read_receiver(base) {
            self.error(
                17,
                base.span,
                "List capacity() requires a local binding or a List call or block result",
            );
        }
        if !arguments.is_empty() {
            self.error(10, expr.span, "capacity() expects 0 arguments");
            return Ty::Error;
        }
        Ty::Primitive("u32")
    }

    pub(super) fn list_get(
        &mut self,
        expr: &Expr,
        base: &Expr,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
    ) -> Ty {
        self.allow_array_value(base);
        let receiver = receiver_hint
            .map(|ty| self.checked_builtin_receiver(base, ty, true))
            .unwrap_or_else(|| self.builtin_receiver(base, true));
        let Ty::List(element) = receiver else {
            self.error(
                17,
                base.span,
                "get() requires a whole List local or a List call or block result",
            );
            return Ty::Error;
        };
        if !self.list_scalar_read_receiver(base) {
            self.error(
                17,
                base.span,
                "get() requires a whole List local or a List call or block result",
            );
        }
        if !is_scalar(&element) {
            self.error(
                22,
                expr.span,
                "get() copies its element, and only primitive elements are copyable; use `items[i]` in place (borrow, share, in-place match or projection) or `pop()` to take the last element out",
            );
        }
        if arguments.len() != 1 {
            self.error(10, expr.span, "get() expects one index");
            return Ty::Error;
        }
        let index_type = Ty::Primitive("u32");
        let index = read_type(self.expr(&arguments[0], Some(&index_type)));
        self.ensure(&index, &index_type, arguments[0].span);
        if index == Ty::Never {
            return Ty::Never;
        }
        self.table.instantiate_enum(
            super::registry::by_id(super::registry::TemplateId::Option),
            vec![ResolvedArgument::Type(*element)],
            expr.span,
        )
    }

    pub(super) fn list_mutation(
        &mut self,
        expr: &Expr,
        base: &Expr,
        method: BuiltinMethod,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
    ) -> Ty {
        self.allow_array_value(base);
        let receiver = receiver_hint.unwrap_or_else(|| self.expr(base, None));
        let mutable_receiver = matches!(
            receiver,
            Ty::List(_)
                | Ty::Box(_)
                | Ty::Reference {
                    access: IrAccess::Share,
                    ..
                }
        );
        let writable = !self.borrowed_projection_root(base)
            && match &base.kind {
                ExprKind::Path(path) => {
                    path.len() == 1
                        && self.lookup(&path[0]).is_some_and(|binding| {
                            mutable_receiver
                                && (binding.mutable || binding.access == IrAccess::Share)
                        })
                }
                // `outer[i].push(x)` writes the element, so the root owner must be
                // a `var` or a `share` parameter.
                ExprKind::Index { .. } | ExprKind::Field { .. } => match super::place_root(base) {
                    Some(path) if path.len() == 1 => self.lookup(&path[0]).is_some_and(|binding| {
                        mutable_receiver
                            && (binding.mutable || binding.access == IrAccess::Share)
                            && !matches!(
                                &binding.ty,
                                Ty::Reference {
                                    access: IrAccess::Borrow,
                                    ..
                                }
                            )
                    }),
                    _ => temporary_root(base) && matches!(receiver, Ty::List(_) | Ty::Box(_)),
                },
                // A freshly returned owner is writable and cleaned up at scope exit.
                ExprKind::Call { .. } => matches!(receiver, Ty::List(_) | Ty::Box(_)),
                _ => false,
            };
        if writable {
            self.note_write_root(base);
        }
        let (receiver, boxed) = super::peel_boxes(read_type(receiver));
        if boxed
            && !matches!(
                base.kind,
                ExprKind::Path(_)
                    | ExprKind::Field { .. }
                    | ExprKind::Index { .. }
                    | ExprKind::Call { .. }
            )
        {
            self.error(
                17,
                base.span,
                "a method through a Box needs the box in a named local, field or element; bind the box to a local first",
            );
            return Ty::Error;
        }
        let Ty::List(element) = receiver else {
            let root = super::root_note(base);
            let name = method.name();
            self.error(17, base.span, format!("{name}() requires a mutable List local, mutable share handle, or share parameter{root}"));
            return Ty::Error;
        };
        if !writable {
            let root = super::root_note(base);
            let name = method.name();
            self.error(17, base.span, format!("{name}() requires a mutable List local, mutable share handle, or share parameter{root}"));
        }
        let expected_arity = match method {
            BuiltinMethod::ListPop | BuiltinMethod::ListClear | BuiltinMethod::ListShrink => 0,
            BuiltinMethod::ListPush
            | BuiltinMethod::ListTryPush
            | BuiltinMethod::ListRemove
            | BuiltinMethod::ListReserve
            | BuiltinMethod::ListTryReserve => 1,
            BuiltinMethod::ListInsert => 2,
            _ => unreachable!("checked list mutation method"),
        };
        if arguments.len() != expected_arity {
            let message = match method {
                BuiltinMethod::ListPop => "pop() takes no arguments",
                BuiltinMethod::ListClear => "clear() takes no arguments",
                BuiltinMethod::ListShrink => "shrink() takes no arguments",
                BuiltinMethod::ListRemove => "remove() expects one index",
                BuiltinMethod::ListReserve => "reserve() expects one count",
                BuiltinMethod::ListTryReserve => "try_reserve() expects one count",
                BuiltinMethod::ListTryPush => "try_push() expects one element",
                BuiltinMethod::ListInsert => "insert() expects an index and an element",
                _ => "push() expects one element",
            };
            self.error(10, expr.span, message);
            return Ty::Error;
        }
        if method == BuiltinMethod::ListPop {
            return self.table.instantiate_enum(
                super::registry::by_id(super::registry::TemplateId::Option),
                vec![ResolvedArgument::Type(*element)],
                expr.span,
            );
        }
        if matches!(method, BuiltinMethod::ListClear | BuiltinMethod::ListShrink) {
            return UNIT;
        }
        if matches!(
            method,
            BuiltinMethod::ListReserve | BuiltinMethod::ListTryReserve
        ) {
            let count_type = Ty::Primitive("u32");
            let count = read_type(self.expr(&arguments[0], Some(&count_type)));
            self.ensure(&count, &count_type, arguments[0].span);
            return if count == Ty::Never {
                Ty::Never
            } else if method == BuiltinMethod::ListTryReserve {
                BOOL
            } else {
                UNIT
            };
        }
        if method == BuiltinMethod::ListRemove {
            let index_type = Ty::Primitive("u32");
            let index = read_type(self.expr(&arguments[0], Some(&index_type)));
            self.ensure(&index, &index_type, arguments[0].span);
            return if index == Ty::Never {
                Ty::Never
            } else {
                *element
            };
        }
        if method == BuiltinMethod::ListInsert {
            let index_type = Ty::Primitive("u32");
            let index = read_type(self.expr(&arguments[0], Some(&index_type)));
            self.ensure(&index, &index_type, arguments[0].span);
            let element = *element;
            self.allow_array_value(&arguments[1]);
            let value = self.expr(&arguments[1], Some(&element));
            self.reject_extraction(&arguments[1], &value);
            self.ensure(&value, &element, arguments[1].span);
            return if index == Ty::Never || value == Ty::Never {
                Ty::Never
            } else {
                UNIT
            };
        }
        let element = *element;
        self.allow_array_value(&arguments[0]);
        let value = self.expr(&arguments[0], Some(&element));
        self.reject_extraction(&arguments[0], &value);
        self.ensure(&value, &element, arguments[0].span);
        if value == Ty::Never {
            Ty::Never
        } else if method == BuiltinMethod::ListTryPush {
            self.table.instantiate_enum(
                super::registry::by_id(super::registry::TemplateId::Option),
                vec![ResolvedArgument::Type(element)],
                expr.span,
            )
        } else {
            UNIT
        }
    }
}

impl Checker {
    /// Elements a List can hold: the types an array can hold, but never a
    /// reference, `(borrow T)?` or a tuple with a List field.
    pub(super) fn check_list_element_support(
        &mut self,
        element: &Ty,
        span: memobits_diagnostics::Span,
    ) {
        if matches!(element, Ty::List(_)) {
            // Nested lists: the inner List owns its block and is released with
            // the outer element cleanup.
            return;
        }
        self.check_element_support(element, span);
    }
}
