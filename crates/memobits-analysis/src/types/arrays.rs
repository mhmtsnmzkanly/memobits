//! Fixed-array element gates and owned-position propagation.
use super::{is_scalar, Checker, Ty};
use memobits_diagnostics::Span;
use memobits_ir::Access as IrAccess;
use memobits_syntax::{Expr, ExprKind, IntegerLiteral};

impl Checker {
    pub(super) fn array_count(&mut self, count: &IntegerLiteral) -> Option<u32> {
        let raw = count.raw.replace('_', "");
        if !raw.bytes().all(|byte| byte.is_ascii_digit()) {
            // A const generic parameter of the specialization being checked.
            let value = self.generic_consts.get(raw.as_str()).copied();
            if value.is_none() {
                self.error(
                    1,
                    count.span,
                    format!("unknown constant '{}' in an array repeat count", count.raw),
                );
            }
            return value;
        }
        let value = raw.parse::<u32>().ok();
        if value.is_none() {
            self.error(
                8,
                count.span,
                "array length exceeds implementation limit u32::MAX",
            );
        }
        value
    }

    /// Executable arrays hold non-Unit primitive, struct/tuple, enum or nested
    /// array elements. String-owning aggregates remain subject to backend gates.
    pub(super) fn check_element_support(&mut self, element: &Ty, span: Span) {
        if self.table.is_borrow_option(element)
            && self.table.borrowed_string_option_depth(element).is_none()
        {
            self.error(17, span, "(borrow T)? cannot be stored in an array");
        } else if self.lowering
            && !matches!(
                element,
                Ty::Error
                    | Ty::Never
                    | Ty::String
                    | Ty::List(..)
                    | Ty::Box(..)
                    | Ty::Array(..)
                    | Ty::Struct(..)
                    | Ty::Tuple(..)
                    | Ty::Enum(..)
            )
            && !matches!(element, Ty::Primitive(kind) if *kind != "Unit")
            && !matches!(element, Ty::Function(..))
        {
            self.error(17, span, "executable arrays support non-Unit primitive, struct/tuple, enum and nested array elements only");
        }
    }

    /// Propagate an owned aggregate position through its expression tails.
    pub(super) fn allow_array_value(&mut self, value: &Expr) {
        match &value.kind {
            ExprKind::ConstArray(inner) => {
                self.allowed_arrays.insert(value as *const Expr as usize);
                self.allow_array_value(inner);
            }
            ExprKind::Array(_)
            | ExprKind::RepeatArray { .. }
            | ExprKind::Struct { .. }
            | ExprKind::Path(_) => {
                self.allowed_arrays.insert(value as *const Expr as usize);
            }
            ExprKind::Block(block) => {
                if let Some(tail) = &block.tail {
                    self.allow_array_value(tail);
                }
            }
            ExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(tail) = &then_branch.tail {
                    self.allow_array_value(tail);
                }
                if let Some(other) = else_branch {
                    self.allow_array_value(other);
                }
            }
            ExprKind::Match { arms, .. } => {
                for arm in arms {
                    self.allow_array_value(&arm.body);
                }
            }
            _ => {}
        }
    }

    pub(super) fn array_allowed(&self, expr: &Expr) -> bool {
        self.allowed_arrays
            .contains(&(expr as *const Expr as usize))
    }

    /// Aggregate projections cannot be moved out by an implicit field or index read.
    pub(super) fn reject_extraction(&mut self, expr: &Expr, ty: &Ty) {
        if self.lowering && self.is_consuming_self_field_extraction(expr, ty) {
            if let Some(facts) = self.facts.as_mut() {
                if let Some(expression) = facts
                    .expressions
                    .iter()
                    .find(|fact| fact.node_addr == expr as *const Expr as usize)
                    .map(|fact| fact.id)
                {
                    if !facts.self_field_extractions.contains(&expression) {
                        facts.self_field_extractions.push(expression);
                    }
                }
            }
            return;
        }
        if self.lowering
            && !is_scalar(ty)
            && !self.contains_reference(ty, &mut std::collections::HashSet::new())
        {
            if let ExprKind::Field { base, .. } = &expr.kind {
                if matches!(
                    base.kind,
                    ExprKind::Call { .. }
                        | ExprKind::Struct { .. }
                        | ExprKind::Tuple(_)
                        | ExprKind::If { .. }
                        | ExprKind::Match { .. }
                        | ExprKind::Block(_)
                ) {
                    let safe_owner = self
                        .facts
                        .as_ref()
                        .and_then(|facts| {
                            facts
                                .expressions
                                .iter()
                                .find(|fact| fact.node_addr == &**base as *const Expr as usize)
                        })
                        .and_then(|fact| match &fact.ty {
                            Some(memobits_ir::Type::Struct(id)) => Some(*id),
                            _ => None,
                        })
                        .is_some_and(|id| {
                            self.table.info(id.0).fields.iter().all(|field| {
                                !self.contains_reference(
                                    &field.ty,
                                    &mut std::collections::HashSet::new(),
                                )
                            })
                        });
                    if safe_owner {
                        if let Some(facts) = self.facts.as_mut() {
                            if let Some(expression) = facts
                                .expressions
                                .iter()
                                .find(|fact| fact.node_addr == expr as *const Expr as usize)
                                .map(|fact| fact.id)
                            {
                                if !facts.temporary_field_extractions.contains(&expression) {
                                    facts.temporary_field_extractions.push(expression);
                                }
                                return;
                            }
                        }
                    }
                }
            }
        }
        let copy_enum = matches!(ty, Ty::Enum(id, _) if self.is_payload_free_enum(*id));
        if self.lowering
            && !is_scalar(ty)
            && !copy_enum
            && !self.failed_fields.contains(&(expr as *const Expr as usize))
            && matches!(expr.kind, ExprKind::Index { .. } | ExprKind::Field { .. })
        {
            let what = if matches!(expr.kind, ExprKind::Field { .. }) {
                "a struct or array field cannot be moved out by field access"
            } else {
                "a struct or array element cannot be moved out by indexing"
            };
            let advice = if matches!(expr.kind, ExprKind::Index { .. }) {
                "borrow or share the element, read a primitive inside it, or take an element out of its owner with `replace`, `swap` or `pop` (`replace(place, value)` and `swap(a, b)` work on any place; `pop` is available on a List)"
            } else {
                "borrow or share the aggregate, or read a primitive inside it"
            };
            self.error(22, expr.span, format!("{what}; only primitive values are copied implicitly and partial moves are deferred, so {advice}"));
        }
    }

    fn is_consuming_self_field_extraction(&self, expr: &Expr, ty: &Ty) -> bool {
        let ExprKind::Field { base, .. } = &expr.kind else {
            return false;
        };
        if !matches!(&base.kind, ExprKind::Path(path) if path.as_slice() == ["self"])
            || is_scalar(ty)
            || self.closure_depth != 0
        {
            return false;
        }
        self.lookup("self").is_some_and(|binding| {
            binding.access == IrAccess::Owned && self.parameter_origins.contains(&binding.origin)
        })
    }
}
