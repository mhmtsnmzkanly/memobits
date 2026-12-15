//! Fixed-array element gates and owned-position propagation.
use super::{ir_type, is_scalar, registry, Checker, ResolvedArgument, Ty};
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

    /// A temporary field chain may move only through owned structs whose
    /// fields contain no references; each level is consumed whole.
    fn temporary_struct_chain(&self, expr: &Expr) -> bool {
        let Some(id) = self
            .facts
            .as_ref()
            .and_then(|facts| {
                facts
                    .expressions
                    .iter()
                    .find(|fact| fact.node_addr == expr as *const Expr as usize)
            })
            .and_then(|fact| match fact.ty {
                Some(memobits_ir::Type::Struct(id)) => Some(id),
                _ => None,
            })
        else {
            return false;
        };
        if self
            .table
            .info(id.0)
            .fields
            .iter()
            .any(|field| self.contains_reference(&field.ty, &mut std::collections::HashSet::new()))
        {
            return false;
        }
        match &expr.kind {
            ExprKind::Field { base, .. } => self.temporary_struct_chain(base),
            ExprKind::Call { .. }
            | ExprKind::Struct { .. }
            | ExprKind::Tuple(_)
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Block(_) => true,
            _ => false,
        }
    }

    /// A temporary owner chain extends `temporary_struct_chain` through owned
    /// `Box` levels and through one element of a temporary List. Every level
    /// is consumed whole and holds a reference-free struct. Facts for a level
    /// are recorded only after its own checks and the rest of the chain pass.
    fn temporary_owner_chain(&mut self, expr: &Expr) -> bool {
        if self.temporary_struct_chain(expr) {
            return true;
        }
        let Some(id) = self.expression_fact(expr).and_then(|fact| match fact.ty {
            Some(memobits_ir::Type::Struct(id)) => Some(id),
            _ => None,
        }) else {
            return self.temporary_box_field(expr);
        };
        if self
            .table
            .info(id.0)
            .fields
            .iter()
            .any(|field| self.contains_reference(&field.ty, &mut std::collections::HashSet::new()))
        {
            return false;
        }
        match &expr.kind {
            ExprKind::Field { base, .. } => self.temporary_owner_chain(base),
            ExprKind::Index { base, .. } => self.temporary_list_element(expr, base),
            _ => false,
        }
    }

    fn expression_fact(&self, expr: &Expr) -> Option<&super::facts::ExpressionFact> {
        self.facts.as_ref().and_then(|facts| {
            facts
                .expressions
                .iter()
                .find(|fact| fact.node_addr == expr as *const Expr as usize)
        })
    }

    /// Record `base[index]` as an element moved out of a temporary List: a
    /// direct temporary, or a List field moved out of a temporary owner chain.
    fn temporary_list_element(&mut self, expr: &Expr, base: &Expr) -> bool {
        if !self
            .expression_fact(base)
            .is_some_and(|fact| matches!(fact.ty, Some(memobits_ir::Type::List(_))))
        {
            return false;
        }
        let Some(expression) = self.expression_fact(expr).map(|fact| fact.id) else {
            return false;
        };
        let rooted = match &base.kind {
            ExprKind::Call { .. }
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Block(_) => true,
            ExprKind::Field { base: owner, .. } => {
                let Some(field) = self.expression_fact(base).map(|fact| fact.id) else {
                    return false;
                };
                let chained = self.temporary_owner_chain(owner);
                if chained {
                    if let Some(facts) = self.facts.as_mut() {
                        if !facts.temporary_field_extractions.contains(&field) {
                            facts.temporary_field_extractions.push(field);
                        }
                    }
                }
                chained
            }
            _ => false,
        };
        if !rooted {
            return false;
        }
        if let Some(facts) = self.facts.as_mut() {
            if !facts.temporary_index_extractions.contains(&expression) {
                facts.temporary_index_extractions.push(expression);
            }
        }
        true
    }

    /// Prepare one owned temporary Box whose value is a reference-free struct.
    /// The Box is a direct temporary or a level of a temporary owner chain.
    fn temporary_box_field(&mut self, expr: &Expr) -> bool {
        let Some((expression, id)) = self
            .facts
            .as_ref()
            .and_then(|facts| {
                facts
                    .expressions
                    .iter()
                    .find(|fact| fact.node_addr == expr as *const Expr as usize)
            })
            .and_then(|fact| match &fact.ty {
                Some(memobits_ir::Type::Box(inner)) => match inner.as_ref() {
                    memobits_ir::Type::Struct(id) => Some((fact.id, *id)),
                    _ => None,
                },
                _ => None,
            })
        else {
            return false;
        };
        let info = self.table.info(id.0);
        if info
            .fields
            .iter()
            .any(|field| self.contains_reference(&field.ty, &mut std::collections::HashSet::new()))
        {
            return false;
        }
        let chained = match &expr.kind {
            ExprKind::Call { .. }
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Block(_) => true,
            ExprKind::Field { base, .. } => self.temporary_owner_chain(base),
            ExprKind::Index { base, .. } => self.temporary_list_element(expr, base),
            _ => false,
        };
        if !chained {
            return false;
        }
        let inner = Ty::Struct(id.0, info.name.into());
        let option = self.table.instantiate_enum(
            registry::by_id(registry::TemplateId::Option),
            vec![ResolvedArgument::Type(inner)],
            expr.span,
        );
        let Some(option) = ir_type(&option) else {
            return false;
        };
        if let Some(facts) = self.facts.as_mut() {
            if !facts
                .temporary_field_unboxes
                .iter()
                .any(|(id, _)| *id == expression)
            {
                facts.temporary_field_unboxes.push((expression, option));
            }
        }
        true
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
                if self.temporary_owner_chain(base) {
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
        if self.lowering
            && !is_scalar(ty)
            && !self.contains_reference(ty, &mut std::collections::HashSet::new())
        {
            if let ExprKind::Index { base, .. } = &expr.kind {
                if self.temporary_list_element(expr, base) {
                    return;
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
