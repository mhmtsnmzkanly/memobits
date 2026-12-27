//! Top-level function, import, and type declaration parsing.
use super::{
    Access, AssociatedTypeBinding, Field, GenericParameter, GenericParameterKind, InterfaceMethod,
    Item, ItemKind, Node, PResult, Parameter, Parser, Type, TypeArgument, TypeDefinition,
    UseMember, Variant, WhereBound,
};

#[derive(Default)]
struct Members {
    types: Vec<AssociatedTypeBinding>,
    methods: Vec<InterfaceMethod>,
}

impl Parser {
    pub(super) fn item(&mut self) -> PResult<Item> {
        let start = self.current().span.start;
        if self.at("async") && self.next_at("fn") {
            return self.task_item(start);
        }
        let public = self.eat("pub");
        let mut item_span = None;
        let test_start = self.current().span;
        let test = self.at("test") && self.next_at("fn");
        if test {
            self.advance();
            if public {
                self.diagnostics.push(super::diagnostic(
                    2,
                    test_start,
                    "a test function cannot be `pub`; write `test fn name() { ... }`",
                ));
            }
        }
        let external = self.eat("extern");
        let constant = !test && !external && self.at("const") && self.next_at("fn");
        if constant {
            self.advance();
        }
        let kind = if self.eat("fn") {
            let name = self.name()?;
            let generic_parameters = self.generic_parameters()?;
            if test && !generic_parameters.is_empty() {
                self.diagnostics.push(super::diagnostic(
                    2,
                    generic_parameters[0].span,
                    format!("test function '{name}' cannot have generic parameters"),
                ));
            }
            self.expect("(")?;
            let mut parameters = Vec::new();
            while !self.at(")") && !self.eof() {
                let start = self.current().span.start;
                let mutable = self.eat("var");
                let name = self.parameter_name()?;
                self.expect(":")?;
                let access = self.access();
                let ty = self.ty()?;
                let default = if self.eat("=") {
                    Some(self.expr(0)?)
                } else {
                    None
                };
                parameters.push(Parameter {
                    span: self.span(start),
                    mutable,
                    name,
                    access,
                    ty,
                    default,
                });
                if !self.eat(",") {
                    break;
                }
            }
            self.expect(")")?;
            if test {
                if let Some(parameter) = parameters.first() {
                    self.diagnostics.push(super::diagnostic(
                        2,
                        parameter.span,
                        format!("test function '{name}' cannot take parameters"),
                    ));
                }
            }
            let result = if self.eat("->") {
                Some(self.ty()?)
            } else {
                None
            };
            let default_result = if self.eat("defaults") {
                Some(self.before_block()?)
            } else {
                None
            };
            if default_result.is_some() && (result.is_none() || external || test) {
                return self.fail("`defaults` requires a result type on a non-external function");
            }
            let return_source = if self.eat("from") {
                Some(self.name()?)
            } else {
                None
            };
            if let (true, Some(result)) = (test, &result) {
                if result.path != ["Unit"] || !result.arguments.is_empty() {
                    self.diagnostics.push(super::diagnostic(
                        2,
                        result.span,
                        format!("test function '{name}' must not return a value; remove the result type"),
                    ));
                }
            }
            let bounds = self.where_bounds()?;
            let body = if external {
                self.expect(";")?;
                super::Block {
                    span: self.span(start),
                    statements: Vec::new(),
                    tail: None,
                }
            } else if self.eat("=>") {
                let body = self.expression_body()?;
                self.eat(";");
                body
            } else {
                self.block()?
            };
            ItemKind::Function {
                constant,
                public,
                external,
                test,
                name,
                generic_parameters,
                bounds,
                parameters,
                result,
                return_source,
                default_result,
                body,
            }
        } else if self.eat("const") {
            let grouped = self.eat("{");
            if grouped && self.at("}") {
                return self.fail("a const group requires at least one typed constant");
            }
            let first = self.constant_member(public)?;
            let mut rest = Vec::new();
            if grouped {
                while self.eat(",") && !self.at("}") {
                    let start = self.current().span.start;
                    let kind = self.constant_member(public)?;
                    rest.push(Node {
                        span: self.span(start),
                        kind,
                    });
                }
                self.expect("}")?;
            }
            self.expect(";")?;
            // Publish no partial group when a later member fails to parse.
            self.pending.extend(rest);
            first
        } else if self.eat("use") {
            let path = self.import_path()?;
            let (alias, group) = if self.eat("::") {
                self.expect("{")?;
                let mut members = Vec::new();
                while !self.at("}") && !self.eof() {
                    let name = self.name()?;
                    let alias = if self.eat("as") {
                        Some(self.name()?)
                    } else {
                        None
                    };
                    members.push(UseMember { name, alias });
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect("}")?;
                if members.is_empty() {
                    return self.fail("a grouped import must contain at least one symbol");
                }
                (None, members)
            } else {
                let alias = if self.eat("as") {
                    Some(self.name()?)
                } else {
                    None
                };
                (alias, Vec::new())
            };
            self.expect(";")?;
            ItemKind::Use {
                public,
                path,
                alias,
                group,
            }
        } else if self.eat("type") {
            let name = self.name()?;
            let generic_parameters = self.generic_parameters()?;
            let bounds = self.where_bounds()?;
            let base = if self.eat(":") {
                Some(self.ty()?)
            } else {
                None
            };
            if base.is_some() && !self.at("{") {
                return self.fail("a derived error type requires a field body");
            }
            let definition = if self.eat("=") {
                let ty = self.ty()?;
                self.expect(";")?;
                TypeDefinition::Alias(ty)
            } else if self.eat("{") {
                let mut fields = Vec::new();
                while !self.at("}") && !self.eof() {
                    let start = self.current().span.start;
                    let public = self.eat("pub");
                    let name = self.name()?;
                    self.expect(":")?;
                    let ty = self.ty()?;
                    let default = if self.eat("=") {
                        Some(self.expr(0)?)
                    } else {
                        None
                    };
                    fields.push(Field {
                        default_helper: None,
                        default,
                        span: self.span(start),
                        public,
                        name,
                        ty,
                    });
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect("}")?;
                TypeDefinition::Struct(fields)
            } else if self.eat("[") {
                let mut variants = Vec::new();
                while !self.at("]") && !self.eof() {
                    let start = self.current().span.start;
                    let name = self.name()?;
                    let mut payload = Vec::new();
                    if self.eat("(") {
                        while !self.at(")") && !self.eof() {
                            payload.push(self.ty()?);
                            if !self.eat(",") {
                                break;
                            }
                        }
                        self.expect(")")?;
                    }
                    variants.push(Variant {
                        span: self.span(start),
                        name,
                        payload,
                    });
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect("]")?;
                TypeDefinition::Enum(variants)
            } else if self.eat(";") {
                TypeDefinition::Bodyless
            } else {
                return self.fail("expected '=', '{', '[', or ';' after type name");
            };
            let declaration_span = self.span(start);
            if self.at("extend") && self.next_at("{") {
                if matches!(&definition, TypeDefinition::Alias(_)) {
                    return self.fail("inherent extensions require a nominal type declaration");
                }
                let extension_start = self.current().span.start;
                self.advance();
                let target = Type {
                    span: declaration_span,
                    path: vec![name.clone()],
                    arguments: generic_parameters
                        .iter()
                        .map(|parameter| match &parameter.kind {
                            GenericParameterKind::Type => TypeArgument::Type(Type {
                                span: parameter.span,
                                path: vec![parameter.name.clone()],
                                arguments: Vec::new(),
                            }),
                            GenericParameterKind::Const(_) => {
                                TypeArgument::Const(parameter.name.clone())
                            }
                        })
                        .collect(),
                };
                let methods = self.inherent_members(&target, public)?;
                self.pending.push(Node {
                    span: self.span(extension_start),
                    kind: ItemKind::InherentExtension {
                        public,
                        target,
                        generic_parameters: generic_parameters.clone(),
                        methods,
                    },
                });
            }
            item_span = Some(declaration_span);
            ItemKind::Type {
                public,
                name,
                generic_parameters,
                bounds,
                definition,
                base,
            }
        } else if self.eat("interface") {
            let name = self.name()?;
            if self.at("<") && self.next_at(">") {
                return self.fail("expected an interface type parameter");
            }
            let generic_parameters = self.generic_parameters()?;
            let mut names = std::collections::HashSet::new();
            for parameter in &generic_parameters {
                if !matches!(parameter.kind, GenericParameterKind::Type) {
                    return self.fail("interface parameters must be types");
                }
                if !names.insert(parameter.name.as_str()) {
                    return self.fail("duplicate interface type parameter");
                }
            }
            let (associated_type_items, methods) = self.interface_methods(false, None)?;
            if associated_type_items
                .iter()
                .any(|b| names.contains(b.name.as_str()))
                || methods
                    .iter()
                    .flat_map(|m| &m.generic_parameters)
                    .any(|p| names.contains(p.name.as_str()))
            {
                return self.fail("interface type parameter is shadowed by a member");
            }
            let associated_types = associated_type_items
                .into_iter()
                .map(|binding| binding.name)
                .collect();
            ItemKind::Interface {
                public,
                generic_parameters,
                name,
                associated_types,
                methods,
            }
        } else if self.eat("extend") {
            let target = self.ty()?;
            if self.eat("of") {
                let interface = self.ty()?;
                let (associated_types, methods) = self.interface_methods(true, None)?;
                ItemKind::Extension {
                    public,
                    target,
                    interface,
                    associated_types,
                    methods,
                }
            } else {
                let methods = self.inherent_members(&target, public)?;
                ItemKind::InherentExtension {
                    public,
                    target,
                    generic_parameters: Vec::new(),
                    methods,
                }
            }
        } else {
            return self.fail("expected function, type, interface, extension, or use declaration");
        };
        Ok(Node {
            span: item_span.unwrap_or_else(|| self.span(start)),
            kind,
        })
    }

    fn constant_member(&mut self, public: bool) -> PResult<ItemKind> {
        let name = self.name()?;
        if !self.at(":") {
            return self.fail(format!(
                "a const needs a type annotation: `const {name}: T = value;`"
            ));
        }
        self.advance();
        let ty = self.ty()?;
        self.expect("=")?;
        let value = self.expr(0)?;
        Ok(ItemKind::Const {
            public,
            name,
            ty,
            value,
        })
    }

    /// Keep named-parameter rejection and its span unchanged, but explain
    /// the access-before-name spelling when it matches a parameter declaration.
    fn parameter_name(&mut self) -> PResult<String> {
        if self.at("borrow") || self.at("share") {
            let followed_by_name = match self.next_kind() {
                Some(super::TokenKind::Word(name)) => self.is_identifier(name),
                _ => false,
            };
            let followed_by_colon = match self.tokens.get(self.pos + 2) {
                Some(token) => matches!(&token.kind, super::TokenKind::Symbol(s) if s == ":"),
                None => false,
            };
            if followed_by_name && followed_by_colon {
                let mut error = super::diagnostic(2, self.current().span, "expected identifier");
                error.help = Some(
                    "write parameter access after the colon: `name: borrow T` or `name: share T`"
                        .into(),
                );
                self.diagnostics.push(error);
                return Err(());
            }
        }
        self.name()
    }

    fn generic_parameters(&mut self) -> PResult<Vec<GenericParameter>> {
        if !self.eat("<") {
            return Ok(Vec::new());
        }
        let mut parameters = Vec::new();
        while !self.at(">") && !self.eof() {
            let start = self.current().span.start;
            let is_const = self.eat("const");
            let name = self.name()?;
            let kind = if is_const {
                self.expect(":")?;
                GenericParameterKind::Const(self.ty()?)
            } else {
                GenericParameterKind::Type
            };
            parameters.push(GenericParameter {
                span: self.span(start),
                name,
                kind,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect(">")?;
        Ok(parameters)
    }

    fn where_bounds(&mut self) -> PResult<Vec<WhereBound>> {
        if !self.eat("where") {
            return Ok(Vec::new());
        }
        let mut bounds = Vec::new();
        loop {
            let start = self.current().span.start;
            let parameter = self.path()?.join("::");
            self.expect(":")?;
            // `T: A + B` is one bound per interface on the same parameter.
            loop {
                let interface = self.ty()?;
                bounds.push(WhereBound {
                    span: self.span(start),
                    parameter: parameter.clone(),
                    interface,
                });
                if !self.eat("+") {
                    break;
                }
            }
            if !self.eat(",") {
                break;
            }
        }
        Ok(bounds)
    }

    fn inherent_members(&mut self, target: &Type, public: bool) -> PResult<Vec<InterfaceMethod>> {
        let (types, methods) = self.interface_methods(true, Some((target, public)))?;
        if !types.is_empty() {
            return self.fail("associated type bindings require an interface extension");
        }
        Ok(methods)
    }

    fn interface_methods(
        &mut self,
        implementation: bool,
        owner: Option<(&Type, bool)>,
    ) -> PResult<(Vec<AssociatedTypeBinding>, Vec<InterfaceMethod>)> {
        self.expect("{")?;
        let mut plain = Members::default();
        let mut groups: Vec<(Type, Members)> = Vec::new();
        while !self.at("}") && !self.eof() {
            let start = self.current().span.start;
            let public = self.eat("pub");
            let is_type = self.eat("type");
            let constant = !is_type && self.eat("const");
            if !is_type && !constant {
                self.expect("fn")?;
            }
            let member_start = self.current().span.start;
            let mut path = self.path()?;
            let (arguments, name) = if self.interface_arguments_ahead() {
                let args = self.call_type_arguments()?;
                if args.is_empty() {
                    return self.fail("expected an interface type argument");
                }
                self.expect("::")?;
                (args, self.name()?)
            } else {
                (vec![], path.pop().unwrap())
            };
            let members = if path.is_empty() {
                &mut plain
            } else {
                if owner.is_none() {
                    return self.fail("qualified members belong in an inherent extension");
                }
                let qualifier = Type {
                    span: self.span(member_start),
                    path,
                    arguments,
                };
                let index = groups
                    .iter()
                    .position(|(ty, _)| crate::associated::same_type(ty, &qualifier))
                    .unwrap_or_else(|| {
                        groups.push((qualifier, Members::default()));
                        groups.len() - 1
                    });
                &mut groups[index].1
            };
            if is_type {
                if public {
                    return self.fail("associated types inherit interface visibility");
                }
                let ty = if implementation {
                    self.expect("=")?;
                    let ty = self.ty()?;
                    self.expect(";")?;
                    Some(ty)
                } else {
                    self.expect(";")?;
                    None
                };
                members.types.push(AssociatedTypeBinding {
                    span: self.span(start),
                    name,
                    ty,
                });
                continue;
            }
            if constant {
                let result = if implementation && self.eat(":=") {
                    None
                } else {
                    self.expect(":")?;
                    let ty = self.ty()?;
                    Some(ty)
                };
                let value = if implementation {
                    if result.is_some() {
                        self.expect("=")?;
                    }
                    Some(self.expr(0)?)
                } else {
                    None
                };
                self.expect(";")?;
                members.methods.push(InterfaceMethod {
                    span: self.span(start),
                    public,
                    name,
                    receiver: Access::Owned,
                    associated: true,
                    constant: true,
                    generic_parameters: vec![],
                    bounds: vec![],
                    parameters: vec![],
                    result,
                    default_result: value,
                    body: None,
                });
                continue;
            }
            // Methods may declare their own type/const parameters and bounds.
            let generic_parameters = self.generic_parameters()?;
            self.expect("(")?;
            let associated = !(self.at("self") || self.at("borrow") || self.at("share"));
            let receiver = if associated {
                Access::Owned
            } else if self.eat("borrow") {
                Access::Borrow
            } else if self.eat("share") {
                Access::Share
            } else {
                Access::Owned
            };
            if !associated {
                self.expect("self")?;
            }
            let mut parameters = Vec::new();
            let mut first = associated;
            while (first || self.eat(",")) && !self.at(")") && !self.eof() {
                first = false;
                let parameter_start = self.current().span.start;
                let mutable = self.eat("var");
                let name = self.parameter_name()?;
                self.expect(":")?;
                let access = self.access();
                let ty = self.ty()?;
                let default = if self.eat("=") {
                    Some(self.expr(0)?)
                } else {
                    None
                };
                parameters.push(Parameter {
                    span: self.span(parameter_start),
                    mutable,
                    name,
                    access,
                    ty,
                    default,
                });
                if associated && !self.at(")") {
                    self.expect(",")?;
                    first = true;
                }
            }
            self.expect(")")?;
            let result = if self.eat("->") {
                Some(self.ty()?)
            } else {
                None
            };
            let default_result = if self.eat("defaults") {
                if !implementation || result.is_none() {
                    return self.fail("`defaults` requires a result type on a method with a body");
                }
                Some(self.before_block()?)
            } else {
                None
            };
            let bounds = self.where_bounds()?;
            let body = if implementation && self.eat("=>") {
                let body = self.expression_body()?;
                self.eat(";");
                Some(body)
            } else if implementation {
                Some(self.block()?)
            } else {
                self.expect(";")?;
                None
            };
            members.methods.push(InterfaceMethod {
                span: self.span(start),
                public,
                name,
                receiver,
                constant: false,
                associated,
                generic_parameters,
                bounds,
                parameters,
                result,
                default_result,
                body,
            });
        }
        self.expect("}")?;
        // Every qualified group has the same representation and checks as
        // one standalone extension, even when members are interleaved.
        if let Some((target, public)) = owner {
            for (interface, members) in groups {
                self.pending.push(Node {
                    span: interface.span,
                    kind: ItemKind::Extension {
                        public: public || members.methods.iter().any(|m| m.public),
                        target: target.clone(),
                        interface,
                        associated_types: members.types,
                        methods: members.methods,
                    },
                });
            }
        }
        Ok((plain.types, plain.methods))
    }
}
