//! Adapt compiler-owned operations directly to the generic analysis pipeline.
//! Labels provide stable locations for diagnostics and traps. They are never parsed.
use super::*;
use memobits_core::library::{self, Declaration, Generic, Method, Step, Ty, Value};

pub fn core_module(source: SourceId, library: &library::Module) -> (String, ParseResult) {
    let mut builder = Builder {
        origin: None,
        source,
        labels: String::new(),
    };
    let mut module = Module { items: vec![] };
    for declaration in (library.build)() {
        builder.declare(declaration, &mut module.items);
    }
    let mut diagnostics = vec![];
    self_type::resolve(&mut module, &mut diagnostics);
    associated::resolve(&mut module, &mut diagnostics);
    (
        builder.labels,
        ParseResult {
            module,
            diagnostics,
            loop_labels: vec![],
            warnings: vec![],
        },
    )
}
fn access(mode: library::Access) -> Access {
    match mode {
        library::Access::Own => Access::Owned,
        library::Access::Borrow => Access::Borrow,
        library::Access::Share => Access::Share,
    }
}
struct Builder {
    origin: Option<Span>,
    source: SourceId,
    labels: String,
}
impl Builder {
    fn span(&mut self) -> Span {
        if let Some(span) = self.origin {
            return span;
        }
        let start = self.labels.len();
        self.labels.push(' ');
        Span {
            source: self.source,
            start,
            end: start + 1,
        }
    }
    fn label(&mut self, name: &str) -> Span {
        self.labels.push('\n');
        let start = self.labels.len();
        self.labels.push_str(name);
        Span {
            source: self.source,
            start,
            end: self.labels.len(),
        }
    }
    fn generics(&mut self, names: Vec<Generic>) -> Vec<GenericParameter> {
        names
            .into_iter()
            .map(|parameter| {
                let (name, kind) = match parameter {
                    Generic::Type(name) => (name, GenericParameterKind::Type),
                    Generic::Size(name) => (
                        name,
                        GenericParameterKind::Const(self.ty(Ty::Named("u32", vec![]))),
                    ),
                };
                GenericParameter {
                    span: self.span(),
                    name: name.into(),
                    kind,
                }
            })
            .collect()
    }
    fn declare(&mut self, d: Declaration, items: &mut Vec<Item>) {
        match d {
            Declaration::Interface(name, types, method) => {
                let span = self.label(name);
                let mut signature = self.method(method);
                signature.body = None;
                items.push(Node {
                    span,
                    kind: ItemKind::Interface {
                        public: true,
                        generic_parameters: vec![],
                        name: name.into(),
                        associated_types: types.into_iter().map(String::from).collect(),
                        methods: vec![signature],
                    },
                });
            }
            Declaration::Record {
                name,
                public,
                generics,
                bound,
                fields,
                public_fields,
                methods,
            } => {
                let span = self.label(name);
                let generic_parameters = self.generics(generics);
                let bounds = bound
                    .into_iter()
                    .map(|interface| WhereBound {
                        span: self.span(),
                        parameter: generic_parameters[0].name.clone(),
                        interface: self.ty(Ty::Named(interface, vec![])),
                    })
                    .collect();
                let target = Type {
                    span,
                    path: vec![name.into()],
                    arguments: generic_parameters
                        .iter()
                        .map(|p| match p.kind {
                            GenericParameterKind::Type => TypeArgument::Type(Type {
                                span: p.span,
                                path: vec![p.name.clone()],
                                arguments: vec![],
                            }),
                            GenericParameterKind::Const(_) => TypeArgument::Const(p.name.clone()),
                        })
                        .collect(),
                };
                let definition = TypeDefinition::Struct(
                    fields
                        .into_iter()
                        .map(|(n, t)| Field {
                            span: self.span(),
                            name: n.into(),
                            ty: self.ty(t),
                            public: public_fields,
                            default: None,
                            default_helper: None,
                        })
                        .collect(),
                );
                items.push(Node {
                    span,
                    kind: ItemKind::Type {
                        public,
                        name: name.into(),
                        generic_parameters: generic_parameters.clone(),
                        bounds,
                        definition,
                        base: None,
                    },
                });
                if !methods.is_empty() {
                    items.push(self.extension(target, generic_parameters, methods));
                }
            }
            Declaration::Specialization(t, methods) => {
                let target = self.ty(t);
                items.push(self.extension(target, vec![], methods));
            }
        }
    }
    fn extension(
        &mut self,
        target: Type,
        generic_parameters: Vec<GenericParameter>,
        methods: Vec<Method>,
    ) -> Item {
        Node {
            span: self.label(&target.path[0]),
            kind: ItemKind::InherentExtension {
                public: true,
                target,
                generic_parameters,
                methods: methods.into_iter().map(|m| self.method(m)).collect(),
            },
        }
    }
    fn method(&mut self, m: Method) -> InterfaceMethod {
        let mut span = self.label(m.name);
        let generic_parameters = self.generics(m.generics);
        let parameters = m
            .parameters
            .into_iter()
            .map(|(n, a, t)| Parameter {
                span: self.span(),
                name: n.into(),
                mutable: false,
                access: access(a),
                ty: self.ty(t),
                default: None,
            })
            .collect();
        let result = m.result.map(|t| self.ty(t));
        let body = Some(self.block(m.body));
        if self.origin.is_none() {
            span.end = self.labels.len();
        }
        InterfaceMethod {
            span,
            public: m.public,
            name: m.name.into(),
            constant: false,
            associated: m.receiver.is_none(),
            receiver: m.receiver.map(access).unwrap_or(Access::Owned),
            generic_parameters,
            bounds: vec![],
            parameters,
            result,
            body,
            default_result: None,
        }
    }
    fn ty(&mut self, t: Ty) -> Type {
        let span = self.span();
        let (name, arguments) = match t {
            Ty::Named(n, args) => (
                n,
                args.into_iter()
                    .map(|t| TypeArgument::Type(self.ty(t)))
                    .collect(),
            ),
            Ty::Array(element, length) => (
                "array",
                vec![
                    TypeArgument::Type(self.ty(*element)),
                    TypeArgument::Const(length.into()),
                ],
            ),
            Ty::Pair(a, b) => (
                "\0tuple",
                [*a, *b]
                    .into_iter()
                    .map(|t| TypeArgument::TupleField {
                        label: None,
                        ty: Box::new(self.ty(t)),
                    })
                    .collect(),
            ),
            Ty::Callback(params, result) => {
                let mut args: Vec<_> = params
                    .into_iter()
                    .map(|(a, t)| TypeArgument::Reference {
                        span: self.span(),
                        access: access(a),
                        referent: self.ty(t),
                    })
                    .collect();
                args.push(TypeArgument::Type(self.ty(*result)));
                ("\0fn", args)
            }
        };
        Type {
            span,
            path: vec![name.into()],
            arguments,
        }
    }
    fn block(&mut self, mut steps: Vec<Step>) -> Block {
        let mut span = self.span();
        let result = if matches!(steps.last(), Some(Step::Result(_))) {
            steps.pop()
        } else {
            None
        };
        let statements = steps.into_iter().map(|s| self.statement(s)).collect();
        let tail = match result {
            Some(Step::Result(v)) => Some(Box::new(self.expr(v))),
            _ => None,
        };
        if self.origin.is_none() {
            span.end = self.labels.len();
        }
        Block {
            span,
            statements,
            tail,
        }
    }
    fn statement(&mut self, s: Step) -> Statement {
        use StatementKind as S;
        let mut span = self.span();
        let kind = match s {
            Step::Bind(n, t, v) => S::Binding {
                mutable: false,
                name: n.into(),
                annotation: t.map(|t| self.ty(t)),
                value: self.expr(v),
            },
            Step::Accumulator(n, t, v) => S::Binding {
                mutable: true,
                name: n.into(),
                annotation: Some(self.ty(t)),
                value: self.expr(v),
            },
            Step::Assign(target, op, v) => S::Assign {
                target: self.expr(target),
                operator: op.into(),
                value: self.expr(v),
            },
            Step::Eval(v) => S::Expression(self.expr(v)),
            Step::Return(v) => S::Return(v.map(|v| self.expr(v))),
            Step::When(c, body) => S::Expression(Node {
                span: self.span(),
                kind: ExprKind::If {
                    condition: self.boxed(c),
                    then_branch: self.block(body),
                    else_branch: None,
                },
            }),
            Step::ForIndex(start, end, steps) => S::RangeLoop {
                binding: "i".into(),
                start: self.expr(start),
                end: self.expr(end),
                body: self.block(steps),
                step: None,
                inclusive: false,
                reversed: false,
            },
            Step::Result(_) => unreachable!("Core results must terminate their block"),
        };
        if self.origin.is_none() {
            span.end = self.labels.len();
        }
        Node { span, kind }
    }
    fn boxed(&mut self, v: Value) -> Box<Expr> {
        Box::new(self.expr(v))
    }
    fn call(
        &mut self,
        callee: Box<Expr>,
        args: Vec<Value>,
        interface: Option<&'static str>,
    ) -> ExprKind {
        ExprKind::Call {
            callee,
            arguments: args.into_iter().map(|v| self.expr(v)).collect(),
            interface: interface.map(|n| self.ty(Ty::Named(n, vec![]))),
            type_arguments: vec![],
            argument_names: vec![],
            argument_order: vec![],
        }
    }
    fn expr(&mut self, v: Value) -> Expr {
        use ExprKind as E;
        let mut span = self.span();
        let kind = match v {
            Value::Unit => E::Tuple(vec![]),
            Value::Binding(n) => E::Path(vec![n]),
            Value::Var(n) => E::Path(vec![n.into()]),
            Value::Number(n) => E::Number(NumberLiteral::plain(n.to_string())),
            Value::Bool(b) => E::Bool(b),
            Value::EmptyList => E::Array(vec![]),
            Value::Field(v, n) => E::Field {
                base: self.boxed(*v),
                name: n.into(),
            },
            Value::Index(v, i) => E::Index {
                base: self.boxed(*v),
                index: self.boxed(*i),
            },
            Value::Call(c, args, interface) => {
                let callee = self.boxed(*c);
                self.call(callee, args, interface)
            }
            Value::Associated(t, n, args) => {
                let callee = Box::new(Node {
                    span: self.span(),
                    kind: E::Path(vec![t.into(), n.into()]),
                });
                self.call(callee, args, None)
            }
            Value::Binary(a, op, b) => E::Binary {
                left: self.boxed(*a),
                operator: op.into(),
                right: self.boxed(*b),
            },
            Value::Not(v) => E::Unary {
                operator: "!".into(),
                operand: self.boxed(*v),
            },
            Value::Cast(v, t) => E::Cast {
                value: self.boxed(*v),
                target: self.ty(t),
            },
            Value::Propagate(v) => E::Propagate(self.boxed(*v)),
            Value::Coalesce(v, fallback) => {
                let span = self.span();
                let marker = |name: &str, slots| Pattern {
                    span,
                    kind: PatternKind::Variant {
                        path: vec![name.into()],
                        slots,
                    },
                };
                let binding = Pattern {
                    span,
                    kind: PatternKind::Binding("$try_value".into()),
                };
                let success = Node {
                    span,
                    kind: E::Path(vec!["$try_value".into()]),
                };
                E::Match {
                    scrutinee: self.boxed(*v),
                    arms: vec![
                        MatchArm {
                            must_diverge: false,
                            mutable: false,
                            span,
                            pattern: marker("$coalesce", vec![binding]),
                            guard: None,
                            body: success,
                        },
                        MatchArm {
                            must_diverge: false,
                            mutable: false,
                            span,
                            pattern: marker("$try_err", vec![]),
                            guard: None,
                            body: self.expr(*fallback),
                        },
                    ],
                }
            }
            Value::Pair(a, b) => E::Tuple(
                [*a, *b]
                    .into_iter()
                    .map(|v| TupleElement {
                        span: self.span(),
                        label: None,
                        value: self.expr(v),
                    })
                    .collect(),
            ),
            Value::Record(t, fields) => {
                let t = self.ty(t);
                E::Struct {
                    path: t.path,
                    type_arguments: t.arguments,
                    fields: fields
                        .into_iter()
                        .map(|(n, v)| FieldInit {
                            span: self.span(),
                            name: n.into(),
                            value: self.expr(v),
                        })
                        .collect(),
                }
            }
            Value::Select(c, a, b) => E::If {
                condition: self.boxed(*c),
                then_branch: self.block(vec![Step::Result(*a)]),
                else_branch: Some(Box::new(Node {
                    span: self.span(),
                    kind: E::Block(self.block(vec![Step::Result(*b)])),
                })),
            },
        };
        if self.origin.is_none() {
            span.end = self.labels.len();
        }
        Node { span, kind }
    }
}

/// Lower a Core body into the syntax shared by the resolver and type checker.
pub fn core_body(origin: Span, steps: Vec<Step>) -> Block {
    Builder {
        source: origin.source,
        origin: Some(origin),
        labels: String::new(),
    }
    .block(steps)
}
