//! Best-effort propagation of literal List capacities through direct calls.
//! Mutable locals, indirect calls and computed values remain unknown.
use super::*;

#[derive(Clone, Copy)]
enum Origin {
    Literal(u32),
    Parameter(usize),
    Source(Source),
}

struct Origins {
    values: HashMap<ValueId, Origin>,
    locals: HashMap<LocalId, Origin>,
}

impl Origins {
    fn new(function: &Function) -> Self {
        let mut result = Self {
            values: HashMap::new(),
            locals: HashMap::new(),
        };
        for (index, &local) in function.parameter_locals.iter().enumerate() {
            if !function.locals[local.0 as usize].mutable {
                result.locals.insert(local, Origin::Parameter(index));
            }
        }
        let mut assigned = HashSet::new();
        let mut ambiguous = HashSet::new();
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            match &instruction.kind {
                InstructionKind::Constant(Constant::Integer(text)) => {
                    if let (Some(value), Some(n)) = (
                        instruction.output,
                        fixed_string_sizes::parse_integer(text).and_then(|n| u32::try_from(n).ok()),
                    ) {
                        result.values.insert(value, Origin::Literal(n));
                    }
                }
                InstructionKind::Copy { source } | InstructionKind::Capture(source) => {
                    if let Some(value) = instruction.output {
                        result.values.insert(value, Origin::Source(source.source));
                    }
                }
                InstructionKind::Assign {
                    target,
                    value,
                    initialize: true,
                } if !function.locals[target.0 as usize].mutable => {
                    if !assigned.insert(*target) {
                        ambiguous.insert(*target);
                    } else {
                        result.locals.insert(*target, Origin::Source(value.source));
                    }
                }
                _ => {}
            }
        }
        for local in ambiguous {
            result.locals.remove(&local);
        }
        result
    }

    fn resolve(&self, mut source: Source) -> Option<Origin> {
        // Bound alias chains, including malformed cycles in unvalidated IR.
        for _ in 0..32 {
            let origin = match source {
                Source::Value(value) => self.values.get(&value),
                Source::Local(local) => self.locals.get(&local),
                Source::Function(_) => None,
            }?;
            match *origin {
                Origin::Source(next) => source = next,
                resolved => return Some(resolved),
            }
        }
        None
    }
}

pub(super) fn requests(
    program: &Program,
    reachable: &BTreeSet<u32>,
    sites: &HashMap<FunctionId, Vec<(usize, &Type)>>,
    aliases: &HashMap<FunctionId, Vec<(LocalId, &Type)>>,
) -> Vec<(u32, Type)> {
    let origins = reachable
        .iter()
        .map(|id| (*id, Origins::new(&program.functions[*id as usize])))
        .collect::<HashMap<_, _>>();
    // Index incoming direct call sites once. Only inspect arguments along
    // paths that lead to a capacity request.
    let mut incoming = HashMap::<FunctionId, Vec<(FunctionId, Vec<Source>)>>::new();
    for &id in reachable {
        for instruction in program.functions[id as usize]
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
        {
            if let InstructionKind::Call { callee, arguments } = &instruction.kind {
                if let Source::Function(target) = callee.source {
                    incoming.entry(target).or_default().push((
                        FunctionId(id),
                        arguments.iter().map(|arg| arg.source).collect(),
                    ));
                }
            }
        }
    }
    struct Walk<'a> {
        origins: &'a HashMap<u32, Origins>,
        incoming: &'a HashMap<FunctionId, Vec<(FunctionId, Vec<Source>)>>,
        remaining: usize,
        path: HashSet<(FunctionId, usize)>,
    }
    impl Walk<'_> {
        fn visit(
            &mut self,
            target: FunctionId,
            index: usize,
            element: &Type,
            out: &mut Vec<(u32, Type)>,
        ) {
            if self.path.len() >= 32 || !self.path.insert((target, index)) {
                return;
            }
            if let Some(calls) = self.incoming.get(&target) {
                for (caller, args) in calls {
                    // Preserve all immediate literal calls. Bound inspections
                    // after the first hop, including literal and unknown inputs.
                    if self.path.len() > 1 {
                        if self.remaining == 0 {
                            break;
                        }
                        self.remaining -= 1;
                    }
                    let Some(source) = args.get(index) else {
                        continue;
                    };
                    match self.origins.get(&caller.0).and_then(|o| o.resolve(*source)) {
                        Some(Origin::Literal(n)) => out.push((n, element.clone())),
                        Some(Origin::Parameter(p)) => {
                            self.visit(*caller, p, element, out);
                        }
                        _ => {}
                    }
                }
            }
            self.path.remove(&(target, index));
        }
    }
    let mut result = Vec::new();
    let mut parameters = sites.clone();
    for (&target, locals) in aliases {
        for &(local, element) in locals {
            match origins
                .get(&target.0)
                .and_then(|o| o.resolve(Source::Local(local)))
            {
                Some(Origin::Literal(n)) => result.push((n, element.clone())),
                Some(Origin::Parameter(index)) => {
                    parameters.entry(target).or_default().push((index, element));
                }
                _ => {}
            }
        }
    }
    for (&target, parameters) in &parameters {
        // Bound work for each independent allocation site. Recursive call
        // cycles are cut at the first repeated parameter on the same path.
        for &(index, element) in parameters {
            let mut walk = Walk {
                origins: &origins,
                incoming: &incoming,
                remaining: 4096,
                path: HashSet::new(),
            };
            walk.visit(target, index, element, &mut result);
        }
    }
    result
}
