//! Structured suspension. Each edge moves exactly the destination's lexical
//! environment. Ordinary ownership analysis checks the generated transitions.
use super::*;
mod operands;
mod saved_calls;
use crate::ast::Statement;
pub(in crate::parser) use saved_calls::resolve_saved_calls;

pub(super) fn needed(tokens: &[Token]) -> bool {
    let mut depth = 0;
    for (i, t) in tokens.iter().enumerate() {
        match &t.kind {
            TokenKind::Symbol(s)
                if s == "("
                    && matches!(tokens.get(i+1).map(|t|&t.kind),Some(TokenKind::Word(w)) if w=="await") =>
            {
                return true
            }
            TokenKind::Symbol(s) if s == "{" => depth += 1,
            TokenKind::Symbol(s) if s == "}" => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            TokenKind::Word(w)
                if w == "if"
                    && matches!(tokens.get(i+1).map(|t| &t.kind),Some(TokenKind::Word(w)) if w=="await")
                    || w == "loop"
                    || (depth == 0 && matches!(w.as_str(), "var" | "return")) =>
            {
                return true
            }
            TokenKind::Word(w)
                if w == "await"
                    && (depth != 0
                        || matches!(tokens.get(i+1).map(|t| &t.kind),Some(TokenKind::Word(w)) if w=="task")) =>
            {
                return true
            }
            _ => {}
        }
    }
    false
}

#[derive(Clone)]
struct Slot {
    name: String,
    ty: String,
    mutable: bool,
}
type Scope = Vec<Slot>;
struct Stage {
    scope: Scope,
    code: String,
    node: Option<Statement>,
}
struct Flow {
    state: String,
    step: String,
    reply: String,
    stages: Vec<Stage>,
    waits: usize,
    lifted: usize,
    saved_calls: std::collections::BTreeMap<String, (String, Span)>,
}
impl Flow {
    fn stage(&mut self, scope: &[Slot]) -> usize {
        let i = self.stages.len();
        self.stages.push(Stage {
            scope: scope.to_vec(),
            code: String::new(),
            node: None,
        });
        i
    }
    fn target(&self, i: usize) -> String {
        let names = self.stages[i]
            .scope
            .iter()
            .map(|v| v.name.as_str())
            .collect::<Vec<_>>();
        format!("{}::At{i}{}", self.state, fields(&names))
    }
    fn jump(&self, i: usize) -> String {
        format!("self.__taskState = {};", self.target(i))
    }
    fn transition(&mut self, from: usize, to: usize) {
        let jump = self.jump(to);
        self.stages[from].code.push_str(&jump);
    }
    fn init(&mut self, at: usize, value: Expr, local: &str, ty: &str, next: usize) {
        self.value(at, value);
        if let Some(Statement {
            kind: StatementKind::Binding { annotation, .. },
            span,
        }) = &mut self.stages[at].node
        {
            let simple = |name: &str| Type {
                span: *span,
                path: vec![name.into()],
                arguments: vec![],
            };
            *annotation = Some(
                if let Some(element) = ty.strip_prefix("List<").and_then(|t| t.strip_suffix('>')) {
                    let mut list = simple("List");
                    list.arguments
                        .push(crate::ast::TypeArgument::Type(simple(element)));
                    list
                } else {
                    simple(ty)
                },
            );
        }
        self.stages[at].code = format!("let {local} := __taskValue; {}", self.jump(next));
    }
    fn value(&mut self, i: usize, expr: Expr) {
        self.stages[i].node = Some(Statement {
            span: expr.span,
            kind: StatementKind::Binding {
                mutable: false,
                name: "\0__taskValue".into(),
                annotation: None,
                value: expr,
            },
        });
    }
}
pub(super) fn fields(values: &[&str]) -> String {
    if values.is_empty() {
        String::new()
    } else {
        format!("({})", values.join(","))
    }
}

impl Parser {
    pub(super) fn flow_task(
        &mut self,
        start: usize,
        name: String,
        params: Vec<Parameter>,
        output: Type,
        protocol: Option<(String, String)>,
    ) -> PResult<Item> {
        let (request, reply) = protocol.unwrap_or_else(|| ("u32".into(), "u32".into()));
        let mut flow = Flow {
            state: format!("__taskStateOf{name}"),
            step: format!("{name}Step"),
            reply,
            stages: vec![],
            waits: 0,
            lifted: 0,
            saved_calls: Default::default(),
        };
        let scope: Scope = params
            .iter()
            .map(|p| Slot {
                name: p.name.clone(),
                ty: list_element(&p.ty).map_or_else(|| "u32".into(), |t| format!("List<{t}>")),
                mutable: false,
            })
            .collect();
        flow.stage(&scope);
        let begin = self.pos;
        let marks = self.mark_requests();
        let end = self.flow_block(&mut flow, scope, 0, None, 0);
        for &i in &marks {
            self.tokens[i].kind = TokenKind::Symbol("(".into());
            self.tokens[i + 1].kind = TokenKind::Word("await".into());
        }
        let end = end?;
        if marks.len() != flow.lifted {
            return self
                .fail("bind earlier work or conditional awaits in separate task statements");
        }
        if flow.stages.len() > 128 {
            return self.fail("task control flow exceeds 128 stages");
        }
        if end.is_some() || flow.waits == 0 {
            return self.fail("expected an await and a final result in the task");
        }
        if self.tokens[begin..self.pos]
            .iter()
            .any(|t| matches!(&t.kind,TokenKind::Word(w) if w=="self"||w.starts_with("__task")))
        {
            return self.fail("reserved task binding");
        }
        let Some((ctor, helpers)) = flow.expand(self.span(start), &name, params, output, &request)
        else {
            return self.fail("invalid task control flow");
        };
        self.pending.extend(helpers);
        Ok(ctor)
    }

    // Transplanted statements run inside poll's private dispatch loop.
    // Only flow_block can translate a task jump into a state transition.
    fn check_task_jumps(&mut self, start: usize) -> PResult<()> {
        if self.tokens[start..self.pos].iter().any(|token| {
            matches!(&token.kind, TokenKind::Word(word) if matches!(word.as_str(), "return" | "break" | "continue"))
        }) {
            return self.fail("use task jumps as separate statements");
        }
        Ok(())
    }

    fn task_before_block(&mut self) -> PResult<Expr> {
        let start = self.pos;
        let expr = self.before_block()?;
        self.check_task_jumps(start)?;
        Ok(expr)
    }

    // Keep the reply in a transient stage. Neither branch (nor a loop
    // back edge) carries it past the consuming test or return.
    fn flow_operand(
        &mut self,
        f: &mut Flow,
        scope: &[Slot],
        issue: usize,
        guard: bool,
    ) -> PResult<usize> {
        let waiting = self.eat("await");
        let mut expr = if guard {
            self.task_before_block()?
        } else {
            self.task_expression()?
        };
        let issue = self.lift(f, scope, issue, &mut expr)?;
        f.value(issue, expr);
        if !waiting {
            return Ok(issue);
        }
        f.waits += 1;
        if f.waits > 32 {
            return self.fail("at most 32 await points per async function");
        }
        let resume = f.stage(scope);
        let consume = f.stage(scope);
        f.stages[consume].scope.push(Slot {
            name: "__taskValue".into(),
            ty: f.reply.clone(),
            mutable: false,
        });
        f.wait(issue, resume, consume, "__taskValue", None);
        Ok(consume)
    }

    // A block ends with an open edge unless its last statement terminated.
    fn flow_block(
        &mut self,
        f: &mut Flow,
        mut scope: Scope,
        mut at: usize,
        edges: Option<(usize, usize)>,
        depth: usize,
    ) -> PResult<Option<usize>> {
        if depth > 24 {
            return self.fail("task control flow exceeds 24 levels");
        }
        while !self.at("}") {
            if f.stages.len() >= 128 {
                return self.fail("task control flow exceeds 128 stages");
            }
            if self.eat("if") {
                let test = self.flow_operand(f, &scope, at, true)?;
                let yes = f.stage(&scope);
                let join = f.stage(&scope);
                self.expect("{")?;
                let yes_end = self.flow_block(f, scope.clone(), yes, edges, depth + 1)?;
                if let Some(end) = yes_end {
                    f.transition(end, join);
                }
                let mut both_closed = false;
                let no = if self.eat("else") {
                    let no = f.stage(&scope);
                    self.expect("{")?;
                    if let Some(end) = self.flow_block(f, scope.clone(), no, edges, depth + 1)? {
                        f.transition(end, join);
                    } else {
                        both_closed = yes_end.is_none();
                    }
                    no
                } else {
                    join
                };
                f.stages[test].code = format!(
                    "if __taskValue {{ {} }} else {{ {} }}",
                    f.jump(yes),
                    f.jump(no)
                );
                if both_closed {
                    self.expect("}")?;
                    return Ok(None);
                }
                at = join;
            } else if self.eat("loop") {
                if !self.at("if") && !self.at("{") {
                    let names = scope.iter().map(|s| s.name.clone()).collect::<Vec<_>>();
                    let index = self.task_binding(&names)?;
                    self.expect("in")?;
                    let range = self.task_before_block()?;
                    if let ExprKind::Path(path) = &range.kind {
                        let Some((list, element)) = scope.iter().find_map(|slot| {
                            if slot.mutable || path.len() != 1 || path[0] != slot.name {
                                return None;
                            }
                            let element = slot.ty.strip_prefix("List<")?.strip_suffix('>')?;
                            Some((slot.name.clone(), element.to_owned()))
                        }) else {
                            return self.fail("task iteration requires an immutable owned List of primitive elements");
                        };
                        self.expect("{")?;
                        let cursor = format!("__taskCursor{at}");
                        let mut inner = scope.clone();
                        inner.push(Slot {
                            name: cursor.clone(),
                            ty: "u32".into(),
                            mutable: true,
                        });
                        let guard = f.stage(&inner);
                        inner.push(Slot {
                            name: index.clone(),
                            ty: element,
                            mutable: false,
                        });
                        let body = f.stage(&inner);
                        let exit = f.stage(&scope);
                        f.stages[at].code = format!("let {cursor} := 0u32; {}", f.jump(guard));
                        f.stages[guard].code=format!("match {list}.get({cursor}) {{ Some({index}) => {{ {cursor} += 1; {} }} None => {{ {} }} }}",f.jump(body),f.jump(exit));
                        if let Some(end) =
                            self.flow_block(f, inner, body, Some((guard, exit)), depth + 1)?
                        {
                            f.transition(end, guard);
                        }
                        at = exit;
                        continue;
                    }
                    let ExprKind::Binary {
                        operator,
                        left,
                        right,
                    } = range.kind
                    else {
                        return self.fail("expected an integer range in task loop");
                    };
                    if !matches!(operator.as_str(), ".." | "..=") {
                        return self.fail("expected a range in task loop");
                    }
                    self.expect("{")?;
                    let limit = format!("__taskBound{at}");
                    let mut inner = scope.clone();
                    inner.push(Slot {
                        name: index.clone(),
                        ty: "u32".into(),
                        mutable: false,
                    });
                    let bound = f.stage(&inner);
                    inner.push(Slot {
                        name: limit.clone(),
                        ty: "u32".into(),
                        mutable: false,
                    });
                    let guard = f.stage(&inner);
                    let body = f.stage(&inner);
                    let advance = f.stage(&inner);
                    let exit = f.stage(&scope);
                    f.init(at, *left, &index, "u32", bound);
                    f.init(bound, *right, &limit, "u32", guard);
                    let cmp = if operator == ".." { "<" } else { "<=" };
                    f.stages[guard].code = format!(
                        "if {index} {cmp} {limit} {{ {} }} else {{ {} }}",
                        f.jump(body),
                        f.jump(exit)
                    );
                    let args = f.stages[guard]
                        .scope
                        .iter()
                        .map(|s| {
                            if s.name == index {
                                format!("{index} + 1")
                            } else {
                                s.name.clone()
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(",");
                    f.stages[advance].code=format!("if {index} == {limit} {{ {} }} else {{ self.__taskState = {}::At{guard}({args}); }}",f.jump(exit),f.state);
                    if let Some(end) =
                        self.flow_block(f, inner, body, Some((advance, exit)), depth + 1)?
                    {
                        f.transition(end, advance);
                    }
                    at = exit;
                    continue;
                }
                let guard = if self.eat("if") {
                    Some(self.flow_operand(f, &scope, at, true)?)
                } else {
                    None
                };
                self.expect("{")?;
                let body = f.stage(&scope);
                let exit = f.stage(&scope);
                if let Some(test) = guard {
                    f.stages[test].code = format!(
                        "if __taskValue {{ {} }} else {{ {} }}",
                        f.jump(body),
                        f.jump(exit)
                    );
                } else {
                    f.transition(at, body);
                }
                if let Some(end) =
                    self.flow_block(f, scope.clone(), body, Some((at, exit)), depth + 1)?
                {
                    f.transition(end, at);
                }
                at = exit;
            } else if self.at("break") || self.at("continue") {
                let Some((head, exit)) = edges else {
                    return self.fail("task jump outside loop");
                };
                f.transition(at, if self.at("break") { exit } else { head });
                self.advance();
                self.expect(";")?;
                self.expect("}")?;
                return Ok(None);
            } else if self.at("let") || self.at("var") {
                let mutable = self.at("var");
                self.advance();
                let names = scope.iter().map(|s| s.name.clone()).collect::<Vec<_>>();
                let local = self.task_binding(&names)?;
                let annotation = if self.eat(":") {
                    let ty = if self.at("List") && self.next_at("<") {
                        let list = self.ty()?;
                        let Some(element) = list_element(&list) else {
                            return self.fail("task List locals require primitive elements");
                        };
                        format!("List<{element}>")
                    } else {
                        self.protocol_name()?
                    };
                    self.expect("=")?;
                    Some(ty)
                } else {
                    self.expect(":=")?;
                    None
                };
                let waiting = self.eat("await");
                let child = if waiting && self.at("task") && !self.next_at("(") {
                    self.advance();
                    let pos = self.pos;
                    let name = self.protocol_name()?;
                    if !self.at("(") || annotation.is_none() || f.step == format!("{name}Step") {
                        return self.fail("expected a typed non-recursive child call");
                    }
                    self.pos = pos;
                    Some(name)
                } else {
                    None
                };
                let mut value = self.task_expression()?;
                at = self.lift(f, &scope, at, &mut value)?;
                self.expect(";")?;
                let ty = if waiting {
                    annotation.unwrap_or_else(|| f.reply.clone())
                } else if let Some(ty) = annotation {
                    ty
                } else {
                    return self.fail("a local crossing task stages requires an explicit type");
                };
                let slot = Slot {
                    name: local.clone(),
                    ty: ty.clone(),
                    mutable,
                };
                if waiting {
                    f.waits += 1;
                    if f.waits > 32 {
                        return self.fail("at most 32 await points per async function");
                    }
                    f.value(at, value);
                    let resume = f.stage(&scope);
                    scope.push(slot);
                    let next = f.stage(&scope);
                    f.wait(at, resume, next, &local, child);
                    at = next;
                } else {
                    scope.push(slot);
                    let next = f.stage(&scope);
                    f.init(at, value, &local, &ty, next);
                    at = next;
                }
            } else {
                if self.at("return") && self.next_at("await") {
                    self.advance();
                    if matches!(self.tokens.get(self.pos+1).map(|t|&t.kind),Some(TokenKind::Word(w)) if w=="task")
                    {
                        self.expect("await")?;
                        self.expect("task")?;
                        let mut call = self.task_expression()?;
                        self.expect(";")?;
                        self.expect("}")?;
                        let ExprKind::Call {
                            callee,
                            arguments,
                            argument_names,
                            type_arguments,
                            ..
                        } = &mut call.kind
                        else {
                            return self.fail("expected a tail call to this task");
                        };
                        if !matches!(&callee.kind,ExprKind::Path(p) if p.len()==1 && f.step==format!("{}Step",p[0]))
                            || argument_names.iter().any(Option::is_some)
                            || !type_arguments.is_empty()
                        {
                            return self.fail("expected a positional tail call to this task");
                        }
                        let target = ExprKind::Path(vec![format!("\0{}", f.state), "At0".into()]);
                        if arguments.is_empty() {
                            call.kind = target;
                        } else {
                            callee.kind = target;
                        }
                        f.value(at, call);
                        f.stages[at].code = "self.__taskState = __taskValue;".into();
                        f.waits += 1;
                        if f.waits > 32 {
                            return self.fail("at most 32 await points per async function");
                        }
                        return Ok(None);
                    }
                    let result = self.flow_operand(f, &scope, at, false)?;
                    self.expect(";")?;
                    self.expect("}")?;
                    f.stages[result].code = format!("return {}::Ready(__taskValue);", f.step);
                    return Ok(None);
                }
                let early = self.eat("return");
                let mut extra = vec![];
                let start = self.pos;
                let (stmt, tail) = if early {
                    let e = self.task_expression()?;
                    self.expect(";")?;
                    (None, Some(e))
                } else {
                    let statement = self.statement(&mut extra)?;
                    self.check_task_jumps(start)?;
                    statement
                };
                if !extra.is_empty() {
                    return self.fail("expected a single task statement");
                }
                if let Some(mut expr) = tail {
                    at = self.lift(f, &scope, at, &mut expr)?;
                    if !early && edges.is_some() {
                        return self.fail("use return for a result inside a loop");
                    }
                    f.value(at, expr);
                    f.stages[at].code = format!("return {}::Ready(__taskValue);", f.step);
                    self.expect("}")?;
                    return Ok(None);
                }
                let Some(mut stmt) = stmt else {
                    return self.fail("expected a task statement");
                };
                match &mut stmt.kind {
                    StatementKind::Assign {
                        target,
                        operator,
                        value,
                    } if matches!(target.kind, ExprKind::Path(_)) => {
                        // A compound write reads its target before any effects
                        // in the RHS, including request construction.
                        if operator != "=" && operands::has_request(&self.tokens[start..self.pos]) {
                            if operator == "??=" {
                                return self.fail("put a conditional await in a separate branch");
                            }
                            if !matches!(&target.kind, ExprKind::Path(p) if p.len() == 1
                                && scope.iter().any(|s| s.name == p[0] && s.mutable
                                    && primitive(&s.ty) && !matches!(s.ty.as_str(), "bool" | "char")))
                            {
                                return self.fail("bind the reply before updating this target");
                            }
                            let binary = operator.strip_suffix('=').unwrap().to_owned();
                            *operator = "=".into();
                            *value = Expr {
                                span: stmt.span,
                                kind: ExprKind::Binary {
                                    operator: binary,
                                    left: Box::new(target.clone()),
                                    right: Box::new(value.clone()),
                                },
                            };
                        }
                        at = self.lift(f, &scope, at, value)?
                    }
                    StatementKind::Expression(expr) => at = self.lift(f, &scope, at, expr)?,
                    StatementKind::Assign { .. } => {}
                    _ => return self.fail("unsupported task statement"),
                }
                f.stages[at].node = Some(stmt);
                let next = f.stage(&scope);
                f.transition(at, next);
                at = next;
            }
        }
        self.expect("}")?;
        Ok(Some(at))
    }
}

impl Flow {
    fn wait(
        &mut self,
        issue: usize,
        resume: usize,
        next: usize,
        local: &str,
        child: Option<String>,
    ) {
        let step = &self.step;
        let receive = |save: String| {
            format!(
                "let (__taskId,__taskAnswer) := match __taskReplace(__taskInput,None) {{
            Some(__taskPair) => __taskPair,
            None => {{ {save} return {step}::Waiting(self.__taskTicket); }}
        }};
        if __taskId != self.__taskTicket {{ {save} return {step}::Waiting(self.__taskTicket); }}"
            )
        };
        let advance=format!("if self.__taskTicket == 4294967295u32 {{ return {step}::Closed; }} self.__taskTicket += 1;");
        if let Some(child) = child {
            self.stages[resume].scope.extend([
                Slot {
                    name: "__taskChild".into(),
                    ty: format!("{child}Task"),
                    mutable: true,
                },
                Slot {
                    name: "__taskInner".into(),
                    ty: "u32".into(),
                    mutable: true,
                },
            ]);
            let save = self.jump(resume);
            let recv = receive(save.clone());
            self.stages[issue].code =
                format!("let __taskChild := __taskValue; let __taskInner := 0u32; {save}");
            self.stages[resume].code = format!(
                "let __taskResponse: (u32,{})? = if __taskInner == 0 {{ None }} else {{
                    {recv} Some((__taskInner,__taskAnswer))
                }};
                match __taskChild.poll(__taskResponse) {{
                    {child}Step::Pending(__taskTicketIn,__taskOut) => {{
                        {advance} __taskInner = __taskTicketIn; {save}
                        return {step}::Pending(self.__taskTicket,__taskOut);
                    }}
                    {child}Step::Ready({local}) => {{ {} }}
                    {child}Step::Closed => {{ return {step}::Closed; }}
                    _ => {{ __taskInner = 0; {save} return {step}::Yielded; }}
                }}",
                self.reply,
                self.jump(next)
            );
        } else {
            self.stages[issue].code = format!(
                "{advance} {} return {step}::Pending(self.__taskTicket,__taskValue);",
                self.jump(resume)
            );
            self.stages[resume].code = format!(
                "{} let {local} := __taskAnswer; {}",
                receive(self.jump(resume)),
                self.jump(next)
            );
        }
    }

    fn expand(
        mut self,
        span: Span,
        name: &str,
        params: Vec<Parameter>,
        output: Type,
        request: &str,
    ) -> Option<(Item, Vec<Item>)> {
        let state = &self.state;
        let step = &self.step;
        let task = format!("{name}Task");
        let mut arms = String::new();
        let mut variants = String::new();
        for (i, stage) in self.stages.iter().enumerate() {
            let types = stage
                .scope
                .iter()
                .map(|s| s.ty.as_str())
                .collect::<Vec<_>>();
            let mut vars = vec![];
            let mut bind = String::new();
            for (j, slot) in stage.scope.iter().enumerate() {
                if slot.mutable {
                    vars.push(format!("__taskSlot{j}"));
                    write!(bind, "var {} := __taskSlot{j};", slot.name).ok()?;
                } else {
                    vars.push(slot.name.clone());
                }
            }
            let vars = vars.iter().map(String::as_str).collect::<Vec<_>>();
            write!(variants, "At{i}{},", fields(&types)).ok()?;
            write!(
                arms,
                "{state}::At{i}{} => {{ {bind} let __taskMarker := 0u32; {} }}",
                fields(&vars),
                stage.code
            )
            .ok()?;
        }
        let code = format!(
            "type {state} [{variants}Done]
            type {step} [Pending(u32,{request}),Ready(u32),Closed,Waiting(u32),Yielded]
            type {task} {{ __taskState:{state}, __taskTicket:u32 }} extend {{
                fn cancel(self) {{}}
                fn poll(share self, __taskReply:(u32,{})?) -> {step} {{
                    var __taskInput := __taskReply;
                    var __taskFuel := 64u32;
                    loop if __taskFuel > 0 {{
                        __taskFuel -= 1;
                        match __taskReplace(self.__taskState,{state}::Done) {{
                            {arms}
                            {state}::Done => {{ return {step}::Closed; }}
                        }}
                    }}
                    {step}::Yielded
                }}
            }}
            fn {name}() -> {task} {{ {task} {{ __taskState:{}, __taskTicket:0 }} }}",
            self.reply,
            self.target(0)
        );
        let (ctor, mut helpers) = skeleton(span, &code, params.clone())?;
        let mut patched = false;
        for item in &mut helpers {
            match &mut item.kind {
                ItemKind::Type {
                    name,
                    definition: TypeDefinition::Enum(variants),
                    ..
                } if name == step => variants.get_mut(1)?.payload[0] = output.clone(),
                ItemKind::Type {
                    definition: TypeDefinition::Enum(variants),
                    ..
                } => {
                    for (variant, stage) in variants.iter_mut().zip(&self.stages) {
                        for (ty, p) in variant.payload.iter_mut().zip(&params) {
                            *ty = p.ty.clone();
                        }
                        for (ty, slot) in variant.payload.iter_mut().zip(&stage.scope) {
                            if let Some((callee, span)) = self.saved_calls.get(&slot.name) {
                                saved_calls::defer(ty, callee, *span);
                            }
                        }
                    }
                }
                ItemKind::InherentExtension { methods, .. } => {
                    let body = methods
                        .iter_mut()
                        .find(|m| m.name == "poll")?
                        .body
                        .as_mut()?;
                    let StatementKind::LoopIf { body, .. } = &mut body.statements.last_mut()?.kind
                    else {
                        return None;
                    };
                    let expr = if let Some(tail) = &mut body.tail {
                        tail.as_mut()
                    } else {
                        let StatementKind::Expression(expr) = &mut body.statements.last_mut()?.kind
                        else {
                            return None;
                        };
                        expr
                    };
                    let ExprKind::Match { arms, .. } = &mut expr.kind else {
                        return None;
                    };
                    if arms.len() != self.stages.len() + 1 {
                        return None;
                    }
                    for (stage, arm) in self.stages.iter_mut().zip(arms) {
                        let ExprKind::Block(block) = &mut arm.body.kind else {
                            return None;
                        };
                        let idx=block.statements.iter().position(|s|matches!(&s.kind,StatementKind::Binding{name,..} if name=="\0__taskMarker"))?;
                        block.statements.splice(idx..=idx, stage.node.take());
                    }
                    patched = true;
                }
                _ => {}
            }
        }
        patched.then_some((ctor, helpers))
    }
}

fn list_element(ty: &Type) -> Option<&str> {
    let [crate::ast::TypeArgument::Type(t)] = ty.arguments.as_slice() else {
        return None;
    };
    let [element] = t.path.as_slice() else {
        return None;
    };
    (ty.path == ["List"] && t.arguments.is_empty() && primitive(element))
        .then_some(element.as_str())
}

fn primitive(element: &str) -> bool {
    matches!(
        element,
        "bool"
            | "char"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "f32"
            | "f64"
    )
}
