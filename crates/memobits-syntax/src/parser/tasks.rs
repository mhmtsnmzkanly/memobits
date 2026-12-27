//! Lower a sequence of host awaits to an ordinary typed state enum. No
//! continuation retains a Wasm stack or an external reference. The normal
//! checker owns all payload moves, branch cleanup and method resolution.
use super::*;
use crate::ast::{Access, ExprKind, Parameter, StatementKind, Type, TypeDefinition};
use std::fmt::Write;

impl Parser {
    pub(crate) fn task_item(&mut self, start: usize) -> PResult<Item> {
        self.expect("async")?;
        self.expect("fn")?;
        let name = self.name()?;
        if name.len() > 128 || name.starts_with("__task") || name == "self" {
            return self.fail("expected an async function name of at most 128 bytes");
        }
        self.expect("(")?;
        let mut params = Vec::new();
        let mut names = Vec::new();
        while !self.at(")") {
            let begin = self.current().span.start;
            let arg = self.task_binding(&names)?;
            self.expect(":")?;
            if self.at("share") || self.at("borrow") {
                return self.fail("async parameters must own their values across await");
            }
            let ty = self.ty()?;
            params.push(Parameter {
                name: arg.clone(),
                ty,
                access: Access::Owned,
                span: self.span(begin),
                mutable: false,
                default: None,
            });
            names.push(arg);
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let output = self.ty()?;
        let protocol = if self.eat("using") {
            self.expect("(")?;
            let request = self.protocol_name()?;
            self.expect(",")?;
            let reply = self.protocol_name()?;
            self.eat(",");
            self.expect(")")?;
            Some((request, reply))
        } else {
            None
        };
        let mut children = Vec::new();
        self.expect("{")?;
        let mut expressions = Vec::new();
        while self.eat("let") {
            if expressions.len() == 32 {
                return self.fail("at most 32 await points per async function");
            }
            let local = self.task_binding(&names)?;
            if protocol.is_some() && self.eat(":") {
                let ty = self.protocol_name()?;
                self.expect("=")?;
                self.expect("await")?;
                self.expect("task")?;
                let pos = self.pos;
                let child = self.protocol_name()?;
                if !self.at("(") || child == name {
                    return self.fail("expected a non-recursive child task call");
                }
                self.pos = pos;
                children.push(Some((child, ty)));
            } else {
                self.expect(":=")?;
                self.expect("await")?;
                children.push(None);
            }
            expressions.push(self.task_expression()?);
            self.expect(";")?;
            names.push(local);
        }
        if expressions.is_empty() {
            return self.fail("expected let name := await request;");
        }
        expressions.push(self.task_expression()?);
        self.expect("}")?;
        let span = self.span(start);
        let Some((constructor, helpers)) = expand(
            span,
            &name,
            params,
            output,
            names,
            expressions,
            Protocol {
                types: protocol,
                children,
            },
        ) else {
            return self.fail("invalid async state machine");
        };
        self.pending.extend(helpers);
        Ok(constructor)
    }

    fn protocol_name(&mut self) -> PResult<String> {
        let id = self.name()?;
        if id.len() > 128
            || id.starts_with("__task")
            || matches!(id.as_str(), "self" | "borrow" | "share")
        {
            return self.fail("expected an owned local type or task name");
        }
        Ok(id)
    }

    fn task_binding(&mut self, names: &[String]) -> PResult<String> {
        let name = self.name()?;
        if names.len() >= 64
            || name.len() > 128
            || name == "self"
            || name == "_"
            || name.starts_with("__task")
            || names.contains(&name)
        {
            return self.fail(
                "expected a unique async binding (maximum 64 bindings and 128 bytes per name)",
            );
        }
        Ok(name)
    }

    fn task_expression(&mut self) -> PResult<Expr> {
        let start = self.pos;
        let expr = self.expr(0)?;
        if self.tokens[start..self.pos].iter().any(|t| matches!(&t.kind, TokenKind::Word(s) if s == "self" || s.starts_with("__task") || s == "return")) {
            return self.fail("async expressions cannot use self, return or reserved task bindings");
        }
        Ok(expr)
    }
}

struct Protocol {
    types: Option<(String, String)>,
    // Constructor and explicit result type at a delegated await.
    children: Vec<Option<(String, String)>>,
}

// Generate control flow only. Parameter types and all application expressions
// are transplanted as parsed nodes, retaining their original source spans.
fn expand(
    span: Span,
    name: &str,
    params: Vec<Parameter>,
    output: Type,
    names: Vec<String>,
    expressions: Vec<Expr>,
    protocol: Protocol,
) -> Option<(Item, Vec<Item>)> {
    let argc = params.len();
    let waits = expressions.len() - 1;
    let state = format!("__taskStateOf{name}");
    let step = format!("{name}Step");
    let task = format!("{name}Task");
    let mut variants = String::from("Done,");
    let mut arms = String::new();
    let mut carry = names[..argc].to_vec();
    let (request, reply, waiting) = match &protocol.types {
        Some((q, r)) => (q.as_str(), r.as_str(), ",Waiting(u32)"),
        None => ("u32", "u32", ""),
    };
    if protocol.types.is_some() {
        // Ticket zero is the initial poll. Each outgoing request advances
        // the parent ticket, even if a new child restarts its own sequence.
        let mut types = vec!["u32".to_owned(); argc];
        for i in 0..=waits {
            let mut payload = carry.clone();
            let mut decl = types.clone();
            let previous = i.checked_sub(1).and_then(|j| protocol.children[j].as_ref());
            if i > 0 {
                payload.push("__taskCurrent".into());
                decl.push("u32".into());
            }
            if let Some((child, _)) = previous {
                payload.extend(["__taskSaved".into(), "__taskInner".into()]);
                decl.extend([format!("{child}Task"), "u32".into()]);
            }
            let fields = |v: &[String]| {
                if v.is_empty() {
                    String::new()
                } else {
                    format!("({})", v.join(","))
                }
            };
            let args = fields(&payload);
            write!(variants, "Stage{i}{},", fields(&decl)).ok()?;
            write!(arms, "{state}::Stage{i}{args} => {{ ").ok()?;
            let save = |index: usize, values: &[String], child: bool| {
                let mut saved = values.to_vec();
                saved.push("__taskNext".into());
                if child {
                    saved.extend(["__taskChild".into(), "__taskLocal".into()]);
                }
                format!(
                    "if __taskCurrent == 4294967295u32 {{ return {step}::Closed; }}
                    let __taskNext := __taskCurrent + 1;
                    self.__taskState = {state}::Stage{index}{};
                    return {step}::Pending(__taskNext,__taskOut);",
                    fields(&saved)
                )
            };
            if i == 0 {
                arms.push_str("let __taskCurrent := 0u32;");
            } else {
                let binding = &names[argc + i - 1];
                let stale=format!("self.__taskState = {state}::Stage{i}{args}; return {step}::Waiting(__taskCurrent);");
                write!(arms,"let (__taskReceived, __taskAnswer) := match __taskReply {{ Some(__taskPair) => __taskPair, None => {{ {stale} }} }};
                    if __taskReceived != __taskCurrent {{ {stale} }}").ok()?;
                if let Some((child, ty)) = previous {
                    let pending = save(i, &carry, true);
                    write!(arms,"var __taskChild := __taskSaved;
                        let {binding}: {ty} = match __taskChild.poll(Some((__taskInner,__taskAnswer))) {{
                            {child}Step::Pending(__taskLocal,__taskOut) => {{ {pending} }}
                            {child}Step::Ready(__taskResult) => __taskResult,
                            _ => {{ return {step}::Closed; }}
                        }};").ok()?;
                    types.push(ty.clone());
                } else {
                    write!(arms, "let {binding} := __taskAnswer;").ok()?;
                    types.push(reply.to_owned());
                }
                carry.push(binding.clone());
            }
            arms.push_str("let __taskValue := 0u32;");
            if i == waits {
                write!(arms, "{step}::Ready(__taskValue) }}").ok()?;
            } else if let Some((child, _)) = &protocol.children[i] {
                let pending = save(i + 1, &carry, true);
                write!(
                    arms,
                    "var __taskStarting := __taskValue;
                    match __taskStarting.poll(None) {{
                        {child}Step::Pending(__taskLocal,__taskOut) => {{
                            let __taskChild := __taskStarting;
                            {pending}
                        }}
                        _ => {step}::Closed,
                    }} }}"
                )
                .ok()?;
            } else {
                write!(
                    arms,
                    "let __taskOut := __taskValue; {} }}",
                    save(i + 1, &carry, false)
                )
                .ok()?;
            }
        }
    } else {
        for i in 0..=waits {
            let mut payload = carry.clone();
            if i > 0 {
                payload.push("__taskRequest".into());
            }
            let decl = if payload.is_empty() {
                String::new()
            } else {
                format!("({})", vec!["u32"; payload.len()].join(","))
            };
            let args = if payload.is_empty() {
                String::new()
            } else {
                format!("({})", payload.join(","))
            };
            write!(variants, "Stage{i}{decl},").ok()?;
            write!(arms, "{state}::Stage{i}{args} => {{ ").ok()?;
            if i > 0 {
                let binding = &names[argc + i - 1];
                write!(
                arms,
                "let (__taskTicket, {binding}) := match __taskReply {{ Some(pair) => pair, None => (0u32,0u32) }};
                if __taskTicket != {i} {{
                    self.__taskState = {state}::Stage{i}{args};
                    return {step}::Pending({i}, __taskRequest);
                }}"
            )
            .ok()?;
                carry.push(binding.clone());
            }
            arms.push_str("let __taskValue := 0u32;");
            if i == waits {
                write!(arms, "{step}::Ready(__taskValue) }}").ok()?;
            } else {
                let next = i + 1;
                let mut saved = carry.clone();
                saved.push("__taskValue".into());
                write!(
                    arms,
                    "self.__taskState = {state}::Stage{next}({});
                {step}::Pending({next}, __taskValue) }}",
                    saved.join(",")
                )
                .ok()?;
            }
        }
    }
    let initial = if argc == 0 {
        String::new()
    } else {
        format!("({})", names[..argc].join(","))
    };
    let code = format!(
        "type {state} [{variants}]
        type {step} [Pending(u32,{request}),Ready(u32),Closed{waiting}]
        type {task} {{ __taskState: {state} }} extend {{
            fn cancel(self) {{}}
            fn poll(share self, __taskReply: (u32,{reply})?) -> {step} {{
                match replace(self.__taskState, {state}::Done) {{
                    {arms}
                    {state}::Done => {step}::Closed,
                }}
            }}
        }}
        fn {name}() -> {task} {{ {task} {{ __taskState: {state}::Stage0{initial} }} }}"
    );
    let mut lexed = lex(span.source, &code);
    // Method lookup distinguishes source spans. Anchor helper definitions
    // inside the ASCII async keyword, leaving the full item for the formatter.
    let mut anchor = span.start;
    for t in &mut lexed.tokens {
        if matches!(&t.kind, TokenKind::Word(w) if w == "fn" || w == "type") {
            anchor = (anchor + 1).min(span.start + 5);
        }
        t.span = Span {
            source: span.source,
            start: anchor,
            end: anchor + 1,
        };
        if let TokenKind::Word(word) = &mut t.kind {
            if word.starts_with("__task") {
                word.insert(0, '\0');
            }
        }
    }
    let mut parsed = parse_tokens(lexed, false, |_, _| {}).0;
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let mut ctor = parsed.module.items.pop()?;
    ctor.span = span;
    let ItemKind::Function { parameters, .. } = &mut ctor.kind else {
        return None;
    };
    let mut captured = false;
    let mut result = false;
    let mut values = expressions.into_iter();
    for item in &mut parsed.module.items {
        match &mut item.kind {
            ItemKind::Type {
                name,
                definition: TypeDefinition::Enum(variants),
                ..
            } if name.strip_prefix('\0') == Some(state.as_str()) => {
                for variant in variants.iter_mut().skip(1) {
                    for (ty, param) in variant.payload.iter_mut().zip(&params) {
                        *ty = param.ty.clone();
                    }
                }
                captured = true;
            }
            ItemKind::Type {
                name,
                definition: TypeDefinition::Enum(variants),
                ..
            } if name == &step => {
                variants.get_mut(1)?.payload[0] = output.clone();
                result = true;
            }
            ItemKind::InherentExtension { methods, .. } => {
                let method = methods.iter_mut().find(|m| m.name == "poll")?;
                let tail = method.body.as_mut()?.tail.as_mut()?;
                let ExprKind::Match { arms, .. } = &mut tail.kind else {
                    return None;
                };
                for arm in arms.iter_mut().take(waits + 1) {
                    let ExprKind::Block(block) = &mut arm.body.kind else {
                        return None;
                    };
                    for s in &mut block.statements {
                        if let StatementKind::Binding { name, value, .. } = &mut s.kind {
                            if name == "\0__taskValue" {
                                *value = values.next()?;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if !captured || !result || values.next().is_some() {
        return None;
    }
    *parameters = params;
    Some((ctor, parsed.module.items))
}
