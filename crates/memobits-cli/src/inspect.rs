//! Source-only inspection. Debug modules never enter publication or the cache.
use super::args::{ensure_help_end, ensure_unique, is_help, take_project, take_value};
use super::compiler::{backend_options, build_exports, build_test_exports, TEST_EXPORT_PREFIX};
use super::diagnostics::{print_warnings, project_error, source_error};
use super::errors::{CliError, CliResult};
use super::external_sources::PreparedGraph;
use super::outcome::CommandOutcome;
use memobits_diagnostics::Span;
use memobits_resolve::{Resolution, Target};
use serde_json::json;
use std::collections::HashMap;
use std::ffi::OsString;
use std::io::{self, BufRead, Read, Write};
use std::path::Path;
use wasmi::{Caller, Config, Engine, Linker, Module, Store, StoreLimits, StoreLimitsBuilder, Val};

const MEMORY: &str = "__mb_debug_memory";
const MAX_FUEL: u64 = 100_000_000;
const MAX_EVENTS: u64 = 2_000_000;
const MAX_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Debug,
    Profile,
    Coverage,
}

struct Point {
    module: String,
    line: usize,
    excerpt: String,
}

#[derive(Default)]
struct Counts {
    hits: u64,
    cpu_ns: u64,
    growth: usize,
}

struct State {
    limits: StoreLimits,
    mode: Mode,
    points: Vec<Point>,
    // Site ids share one counter per executable line.
    lines: Vec<usize>,
    counts: Vec<Counts>,
    stop: Option<usize>,
    step: bool,
    last: Option<usize>,
    events: u64,
    last_cpu: u64,
    bytes: usize,
    quit: bool,
}

#[cfg(target_os = "linux")]
fn cpu() -> u64 {
    use rustix::time::{clock_gettime, ClockId};
    let t = clock_gettime(ClockId::ThreadCPUTime);
    (t.tv_sec as u64) * 1_000_000_000 + t.tv_nsec as u64
}

#[cfg(not(target_os = "linux"))]
fn cpu() -> u64 {
    0
}

fn locations(resolution: &Resolution, sites: &[Span]) -> CliResult<(Vec<Point>, Vec<usize>)> {
    let mut groups = HashMap::new();
    for (i, span) in sites.iter().enumerate() {
        groups.entry(span.source).or_insert_with(Vec::new).push(i);
    }
    let mut points = Vec::new();
    let mut lines = vec![usize::MAX; sites.len()];
    for (module, source) in &resolution.modules {
        let Some(mut ids) = groups.remove(&source.id) else {
            continue;
        };
        ids.sort_unstable_by_key(|&i| sites[i].start);
        let mut start = 0;
        let mut line = 1;
        let mut previous = 0;
        for id in ids {
            let offset = sites[id].start;
            if source.text.get(offset..sites[id].end).is_none() {
                return Err(CliError::export("invalid source span in inspection module"));
            }
            for (pos, byte) in source.text[previous..offset].bytes().enumerate() {
                if byte == b'\n' {
                    line += 1;
                    start = previous + pos + 1;
                }
            }
            previous = offset;
            if points
                .last()
                .is_none_or(|p: &Point| p.line != line || p.module != *module)
            {
                let excerpt = source.text[start..]
                    .chars()
                    .take_while(|&c| c != '\n')
                    .take(200)
                    .flat_map(|c| c.escape_debug())
                    .collect();
                points.push(Point {
                    module: module.clone(),
                    line,
                    excerpt,
                });
            }
            lines[id] = points.len() - 1;
        }
    }
    if !groups.is_empty() {
        return Err(CliError::export("unknown inspection source"));
    }
    Ok((points, lines))
}

impl State {
    fn account(&mut self, bytes: usize, now: u64) {
        if self.mode == Mode::Profile {
            if let Some(i) = self.last {
                self.counts[i].cpu_ns += now.saturating_sub(self.last_cpu);
                self.counts[i].growth += bytes.saturating_sub(self.bytes);
            }
        }
        self.bytes = bytes;
    }

    fn pause(&mut self, i: usize) -> Result<(), wasmi::Error> {
        let point = &self.points[i];
        let mut out = io::stdout().lock();
        let mut input = io::stdin().lock();
        let explain = |e: io::Error| wasmi::Error::new(e.to_string());
        writeln!(
            out,
            "Stopped {}:{}  {}",
            point.module, point.line, point.excerpt
        )
        .map_err(explain)?;
        loop {
            write!(out, "debug> ").map_err(explain)?;
            out.flush().map_err(explain)?;
            let mut line = String::new();
            let n = input
                .by_ref()
                .take(4097)
                .read_line(&mut line)
                .map_err(explain)?;
            if n > 4096 {
                return Err(wasmi::Error::new("debug command too long"));
            }
            let command = line.trim();
            match command {
                "s" | "step" => {
                    self.step = true;
                    return Ok(());
                }
                "c" | "continue" => {
                    self.step = false;
                    return Ok(());
                }
                "q" | "quit" => self.quit = true,
                "" if n == 0 => self.quit = true,
                "stats" => writeln!(out, "{} events, {} linear bytes", self.events, self.bytes)
                    .map_err(explain)?,
                "clear" => self.stop = None,
                _ if command.starts_with("break ") => {
                    match breakpoint(&self.points, command[6..].trim()) {
                        Ok(id) => self.stop = Some(id),
                        Err(_) => writeln!(out, "No executable line there").map_err(explain)?,
                    }
                }
                _ => writeln!(
                    out,
                    "step | continue | break MODULE:LINE | clear | stats | quit"
                )
                .map_err(explain)?,
            }
            if self.quit {
                return Err(wasmi::Error::new("debug session closed"));
            }
        }
    }

    fn visit(&mut self, site: i32, bytes: usize) -> Result<(), wasmi::Error> {
        let &i = self
            .lines
            .get(site as usize)
            .ok_or_else(|| wasmi::Error::new("unknown inspection site"))?;
        if self.events >= MAX_EVENTS {
            return Err(wasmi::Error::new("inspection event limit exceeded"));
        }
        self.account(bytes, if self.mode == Mode::Profile { cpu() } else { 0 });
        self.events += 1;
        self.counts[i].hits += 1;
        if self.mode == Mode::Debug && (self.step || self.stop == Some(i)) && self.last != Some(i) {
            self.pause(i)?;
        }
        self.last = Some(i);
        if self.mode == Mode::Profile {
            self.last_cpu = cpu();
        }
        Ok(())
    }
}

fn breakpoint(points: &[Point], arg: &str) -> CliResult<usize> {
    let missing = || {
        CliError::usage(format!(
            "no executable line at '{arg}' (expected MODULE:LINE)"
        ))
    };
    let (module, line) = arg.rsplit_once(':').ok_or_else(missing)?;
    let number: usize = line.parse().map_err(|_| missing())?;
    points
        .iter()
        .position(|p| p.module == module && p.line == number)
        .ok_or_else(missing)
}

fn inspect_error(error: impl std::fmt::Display) -> CliError {
    CliError::export(format!("inspection failed: {error}"))
}

pub(super) fn command(
    command: &std::ffi::OsStr,
    mut args: impl Iterator<Item = OsString>,
) -> CliResult<CommandOutcome> {
    let mode = if command == "debug" {
        Mode::Debug
    } else if command == "profile" {
        Mode::Profile
    } else {
        Mode::Coverage
    };
    let mut selected = None;
    let mut stop = None;
    let mut fuel = None;
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandOutcome::success(super::help()));
        }
        if arg == "--project" {
            take_project(&mut selected, &mut args)?;
        } else if arg == "--break" && mode == Mode::Debug {
            ensure_unique(stop.is_some(), "--break")?;
            stop = Some(
                take_value(&mut args, "--break requires MODULE:LINE")?
                    .into_string()
                    .map_err(|_| CliError::usage("invalid breakpoint"))?,
            );
        } else if arg == "--fuel" {
            ensure_unique(fuel.is_some(), "--fuel")?;
            let n = take_value(&mut args, "--fuel requires a positive integer")?;
            fuel = Some(
                n.to_str()
                    .and_then(|s| s.parse::<u64>().ok())
                    .filter(|v| (1..=MAX_FUEL).contains(v))
                    .ok_or_else(|| {
                        CliError::usage(format!("inspection fuel must be 1..={MAX_FUEL}"))
                    })?,
            );
        } else {
            return Err(CliError::usage(format!(
                "unexpected inspection argument '{}'",
                arg.to_string_lossy()
            )));
        }
    }
    let (project, web) = crate::web_project::resolve(Path::new("."), selected.as_deref(), None)
        .map_err(project_error)?;
    // Only implicit Web unit tests can omit the application grant. The
    // private emitter rejects every reachable guest import, and the linker
    // supplies only the compiler's trace hook.
    if !web || mode != Mode::Coverage {
        super::permissions::Grants::default().resolve(Some(&project), None)?;
    }
    let graph = PreparedGraph::load(project, Some(false))?;
    let compilation = graph.compilation();
    if !compilation.binary_artifacts.is_empty() {
        return Err(CliError::export(
            "inspection requires internal source dependencies",
        ));
    }
    let project = &compilation.project;
    let tests = mode == Mode::Coverage;
    let resolution = memobits_compiler::resolve(
        &compilation,
        if tests {
            Target::Test
        } else {
            Target::Application
        },
    );
    print_warnings(&resolution.warnings, &resolution);
    if !resolution.diagnostics.is_empty() {
        return Err(source_error(resolution.diagnostics.clone(), &resolution));
    }
    let program =
        memobits_compiler::lower(project, &resolution).map_err(|d| source_error(d, &resolution))?;
    let exports = if tests {
        build_test_exports(&resolution, &program)?
    } else {
        build_exports(project, &resolution, &program, false)?
    };
    if exports.is_empty() {
        return Err(CliError::usage("coverage requires at least one test"));
    }
    let options = backend_options(project, &program, &exports)?;
    let output = if tests {
        memobits_wasm::Output::Library(&exports)
    } else {
        memobits_wasm::Output::Application(exports["main"])
    };
    let (compiled, sites) = memobits_wasm::compile_debug(&program, output, &options)
        .map_err(|d| source_error(d, &resolution))?;
    let (points, lines) = locations(&resolution, &sites)?;
    let stop = stop.map(|arg| breakpoint(&points, &arg)).transpose()?;
    let state = State {
        limits: StoreLimitsBuilder::new().memory_size(MAX_BYTES).build(),
        mode,
        counts: (0..points.len()).map(|_| Counts::default()).collect(),
        points,
        lines,
        stop,
        step: stop.is_none(),
        last: None,
        events: 0,
        last_cpu: 0,
        bytes: 0,
        quit: false,
    };
    execute(
        &compiled.bytes,
        state,
        exports.keys(),
        fuel.unwrap_or(MAX_FUEL),
    )
}

fn execute<'a>(
    bytes: &[u8],
    mut state: State,
    exports: impl Iterator<Item = &'a String>,
    fuel: u64,
) -> CliResult<CommandOutcome> {
    let mut config = Config::default();
    config.consume_fuel(true);
    let engine = Engine::new(&config);
    let module = Module::new(&engine, bytes).map_err(inspect_error)?;
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap(
            "memobits:debug",
            "site",
            |mut caller: Caller<'_, State>, site: i32| {
                let bytes = caller
                    .get_export(MEMORY)
                    .and_then(|e| e.into_memory())
                    .map_or(0, |m| m.data_size(&caller));
                caller.data_mut().visit(site, bytes)
            },
        )
        .map_err(inspect_error)?;
    let mut invocations = Vec::new();
    let mut ok = true;
    for name in exports {
        // Only the report and instrumentation budget survive a test. Never
        // reuse the instance, globals, memory or the previous line cursor.
        state.last = None;
        let mut store = Store::new(&engine, state);
        store.limiter(|s| &mut s.limits);
        store.set_fuel(fuel).map_err(inspect_error)?;
        let instance = linker
            .instantiate_and_start(&mut store, &module)
            .map_err(inspect_error)?;
        let memory = instance.get_memory(&store, MEMORY);
        let initial = memory.map_or(0, |m| m.data_size(&store));
        store.data_mut().bytes = initial;
        let function = instance
            .get_func(&store, name)
            .ok_or_else(|| inspect_error("missing inspection entry"))?;
        let mut results = function
            .ty(&store)
            .results()
            .iter()
            .copied()
            .map(Val::default_for_ty)
            .collect::<Vec<_>>();
        let start = cpu();
        let result = function.call(&mut store, &[], &mut results);
        let end = cpu();
        let duration = end.saturating_sub(start);
        let used = fuel - store.get_fuel().map_err(inspect_error)?;
        let final_bytes = memory.map_or(0, |m| m.data_size(&store));
        state = store.into_data();
        state.account(final_bytes, end);
        if state.quit {
            return Ok(CommandOutcome::success("Session closed\n".into()));
        }
        let error = result.err().map(|e| {
            if let Some(last) = state.last {
                let p = &state.points[last];
                format!("{e} (last probe {}:{})", p.module, p.line)
            } else {
                e.to_string()
            }
        });
        if state.mode == Mode::Debug {
            if let Some(error) = error {
                return Err(inspect_error(error));
            }
            return Ok(CommandOutcome::success(format!(
                "Completed {} events, {used} fuel, {final_bytes} linear bytes\n",
                state.events
            )));
        }
        ok &= error.is_none();
        invocations.push(json!({
            "name":name.strip_prefix(TEST_EXPORT_PREFIX).unwrap_or(name),
            "error":error, "fuel":used, "initial_bytes":initial, "final_bytes":final_bytes,
            "thread_cpu_ns":(state.mode==Mode::Profile && cfg!(target_os="linux")).then_some(duration),
        }));
        if state.events >= MAX_EVENTS && !ok {
            break;
        }
    }
    let mut lines = Vec::new();
    let mut covered = 0;
    for (point, count) in state.points.iter().zip(&state.counts) {
        covered += usize::from(count.hits != 0);
        let mut row = json!({"module":point.module,"line":point.line,"hits":count.hits});
        if state.mode == Mode::Profile {
            row["growth_bytes"] = json!(count.growth);
            row["thread_cpu_ns"] = json!(cfg!(target_os = "linux").then_some(count.cpu_ns));
        }
        lines.push(row);
    }
    let report = json!({
        "mode":if state.mode==Mode::Coverage {"coverage"} else {"profile"},
        "scope":"reachable_probe_lines",
        "complete":ok,
        "covered_lines":covered, "executable_lines":lines.len(),
        "events":state.events,"runs":invocations,"lines":lines
    });
    Ok(CommandOutcome::report(format!("{report}\n"), ok))
}
