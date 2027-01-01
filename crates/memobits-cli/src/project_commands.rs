use super::args::{ensure_help_end, ensure_unique, is_help, set_flag, take_project, take_value};
use super::artifacts::{
    default_build_output, default_test_output, include_external_dependency_closures, publish_build,
    validate_fixed_dependencies,
};
use super::compiler::{backend_options, build_exports, compile_tests, package_interface};
use super::diagnostics::{print_warnings, project_error, source_error};
use super::errors::{CliError, CliResult};
use super::external_sources::PreparedGraph;
use super::outcome::CommandOutcome;
use super::{component, help, plural};
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity};
use memobits_project::{DependencyKind, PackageGraph};
use memobits_resolve::Target;
use std::{
    ffi::OsString,
    fmt::Write,
    path::{Path, PathBuf},
};

// Compare destinations even on a cold build, before either file exists.
// Resolve existing directory aliases before handling any missing/.. pairs.
fn check_cache_destination(dir: &Path, output: &Path) -> CliResult<()> {
    fn directory(path: &Path) -> CliResult<PathBuf> {
        let path = if path.as_os_str().is_empty() {
            Path::new(".")
        } else {
            path
        };
        if let Ok(dir) = path.canonicalize() {
            return Ok(dir);
        }
        // Match the prefix of existing destinations even when the first
        // component is missing (Windows canonical paths are verbatim).
        let mut result = Path::new(".")
            .canonicalize()
            .map_err(|e| CliError::file(".", e))?;
        for part in path.components() {
            use std::path::Component;
            match part {
                Component::CurDir => continue,
                Component::ParentDir => {
                    result.pop();
                }
                _ => result.push(part),
            }
            if matches!(part, Component::Normal(_)) {
                match result.canonicalize() {
                    Ok(resolved) => result = resolved,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => return Err(CliError::file(result.display(), e)),
                }
            }
        }
        Ok(result)
    }
    // Only probe plausible aliases. Case handling can vary between mounted
    // filesystems and even between directories on the same volume.
    fn overlaps(a: &Path, b: &Path) -> CliResult<bool> {
        if a.starts_with(b) || b.starts_with(a) {
            return Ok(true);
        }
        if !a
            .iter()
            .zip(b)
            .all(|(left, right)| left.eq_ignore_ascii_case(right))
        {
            return Ok(false);
        }
        let mut parent = PathBuf::new();
        for (left, right) in a.iter().zip(b) {
            if left != right {
                let l = parent.join(left);
                let r = parent.join(right);
                if l.exists() != r.exists() {
                    return Ok(false);
                }
                #[cfg(unix)]
                if let (Ok(x), Ok(y)) = (l.metadata(), r.metadata()) {
                    use std::os::unix::fs::MetadataExt;
                    if (x.dev(), x.ino()) != (y.dev(), y.ino()) {
                        return Ok(false);
                    }
                    parent.push(left);
                    continue;
                }
                if let Some(dir) = parent.ancestors().find(|p| p.is_dir()) {
                    // A missing directory will inherit its parent's case behavior.
                    // Never open an existing file for writing, including a symlink.
                    let name = format!(".mb-case-{}", std::process::id());
                    let probe = dir.join(&name);
                    if let Ok(file) = std::fs::File::create_new(&probe) {
                        drop(file);
                        let alias = dir.join(name.to_ascii_uppercase()).try_exists();
                        std::fs::remove_file(&probe)
                            .map_err(|e| CliError::file(probe.display(), e))?;
                        if matches!(alias, Ok(false)) {
                            return Ok(false);
                        }
                    }
                }
            }
            parent.push(left);
        }
        Ok(true)
    }
    let cache = directory(dir)?.join(super::build_cache::FILE);
    let Some(name) = output.file_name() else {
        return Err(CliError::usage("expected an output file"));
    };
    let artifact = directory(output.parent().unwrap_or(Path::new(".")))?.join(name);
    for destination in [
        artifact.with_extension("json"),
        artifact.with_extension("wit"),
        super::artifacts::dependency_directory(&artifact),
        super::artifacts::debug_path(&artifact),
        artifact,
    ] {
        if overlaps(&cache, &destination)? {
            return Err(CliError::usage("build cache conflicts with output"));
        }
    }
    Ok(())
}

pub(super) fn project_command(
    command: OsString,
    mut args: impl Iterator<Item = OsString>,
) -> CliResult<CommandOutcome> {
    if command != "project"
        && command != "clean"
        && command != "deps"
        && command != "lock"
        && command != "resolve"
        && command != "analyze-project"
        && command != "ownership-project"
        && command != "build"
        && command != "check"
    {
        return Err(CliError::usage(format!(
            "unknown command '{}'; use mb --help",
            command.to_string_lossy()
        )));
    }
    let mut cache_dir = None;
    let mut training = None;
    let mut report_path = None;
    let mut profile_path = None;
    let mut selected = None;
    let mut host = None;
    let mut library = false;
    let mut tests = false;
    let mut core_output = false;
    let mut session = false;
    let mut strip = false;
    let mut split_debug = false;
    let mut function_names = false;
    let mut optimize = false;
    let mut explain = false;
    let mut return_copies = false;
    let mut fixed_indices = false;
    let mut inline = false;
    let mut fold = false;
    let mut prune = false;
    let mut output = None;
    let mut lock_check = false;
    let mut lock_diff = false;
    let mut why = None;
    let mut locked = false;
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandOutcome::success(help()));
        }
        if arg == "--host" {
            super::args::take_host(&mut host, &mut args)?;
            continue;
        }
        if arg == "--lib"
            && (command == "resolve"
                || command == "analyze-project"
                || command == "ownership-project"
                || command == "build"
                || command == "check")
        {
            set_flag(&mut library, "--lib")?;
            continue;
        }
        if arg == "--tests" && (command == "build" || command == "check") {
            set_flag(&mut tests, "--tests")?;
            continue;
        }
        if arg == "--why" && command == "deps" {
            ensure_unique(why.is_some(), "--why")?;
            // A manifest name may start with a hyphen.
            let value = args
                .next()
                .ok_or_else(|| CliError::usage("--why requires a dependency name or alias"))?;
            let name = value
                .into_string()
                .ok()
                .filter(|s| memobits_package_abi::artifact::valid_identity_atom(s))
                .ok_or_else(|| CliError::usage("invalid --why dependency name or alias"))?;
            why = Some(name);
            continue;
        }
        if arg == "--diff" && command == "lock" {
            set_flag(&mut lock_diff, "--diff")?;
            continue;
        }
        if arg == "--check" && command == "lock" {
            set_flag(&mut lock_check, "--check")?;
            continue;
        }
        if arg == "--locked" && (command == "build" || command == "check") {
            set_flag(&mut locked, "--locked")?;
            continue;
        }
        if arg == "--optimize" && command == "build" {
            set_flag(&mut optimize, "--optimize")?;
            continue;
        }
        if arg == "--explain-optimizations" && command == "build" {
            set_flag(&mut explain, "--explain-optimizations")?;
            continue;
        }
        if arg == "--return-copies" && command == "build" {
            set_flag(&mut return_copies, "--return-copies")?;
            continue;
        }
        if arg == "--fixed-indices" && command == "build" {
            set_flag(&mut fixed_indices, "--fixed-indices")?;
            continue;
        }
        if arg == "--inline-comparisons" && command == "build" {
            set_flag(&mut inline, "--inline-comparisons")?;
            continue;
        }
        if arg == "--fold-constants" && command == "build" {
            set_flag(&mut fold, "--fold-constants")?;
            continue;
        }
        if arg == "--dead-code" && command == "build" {
            set_flag(&mut prune, "--dead-code")?;
            continue;
        }
        if arg == "--function-names" && command == "build" {
            set_flag(&mut function_names, "--function-names")?;
            continue;
        }
        if arg == "--split-debug" && command == "build" {
            set_flag(&mut split_debug, "--split-debug")?;
            continue;
        }
        if arg == "--strip" && command == "build" {
            set_flag(&mut strip, "--strip")?;
            continue;
        }
        if arg == "--session" && command == "build" {
            set_flag(&mut session, "--session")?;
            continue;
        }
        if arg == "--core" && command == "build" {
            set_flag(&mut core_output, "--core")?;
            continue;
        }
        if command == "build"
            && (arg == "--profile-generate" || arg == "--profile-use" || arg == "--profile-report")
        {
            let (slot, name) = if arg == "--profile-generate" {
                (&mut training, "--profile-generate")
            } else if arg == "--profile-report" {
                (&mut report_path, "--profile-report")
            } else {
                (&mut profile_path, "--profile-use")
            };
            ensure_unique(slot.is_some(), name)?;
            let path = take_value(&mut args, "expected a profile path")?;
            if path.is_empty() {
                return Err(CliError::usage("empty profile path"));
            }
            *slot = Some(PathBuf::from(path));
            continue;
        }
        if arg == "--cache-dir" && command == "build" {
            ensure_unique(cache_dir.is_some(), "--cache-dir")?;
            let dir = PathBuf::from(take_value(
                &mut args,
                "--cache-dir requires a trusted directory",
            )?);
            if dir.as_os_str().is_empty() {
                return Err(CliError::usage("empty cache directory"));
            }
            cache_dir = Some(dir);
            continue;
        }
        if arg == "--output" && command == "build" {
            ensure_unique(output.is_some(), "--output")?;
            let value = take_value(&mut args, "--output requires a file path")?;
            output = Some(PathBuf::from(value));
            continue;
        }
        if arg != "--project" {
            return Err(CliError::usage(format!(
                "unexpected argument '{}'; use mb --help",
                arg.to_string_lossy()
            )));
        }
        take_project(&mut selected, &mut args)?;
    }
    if tests && cache_dir.is_some() {
        return Err(CliError::usage(
            "--cache-dir cannot be combined with --tests",
        ));
    }
    let manual = fold || prune || inline || fixed_indices || return_copies;
    if lock_diff && lock_check {
        return Err(CliError::usage(
            "--diff and --check are separate lock operations",
        ));
    }
    if report_path.is_some()
        && (training.is_some()
            || profile_path.is_some()
            || library
            || tests
            || session
            || strip
            || split_debug
            || function_names
            || manual
            || optimize
            || explain
            || output.is_some()
            || cache_dir.is_some())
    {
        return Err(CliError::usage(
            "--profile-report only inspects an application profile",
        ));
    }
    if training.is_some()
        && (library
            || tests
            || session
            || strip
            || split_debug
            || function_names
            || manual
            || optimize
            || explain
            || output.is_some()
            || profile_path.is_some()
            || cache_dir.is_some())
    {
        return Err(CliError::usage(
            "--profile-generate trains an application and writes only a new profile",
        ));
    }
    if profile_path.is_some() && (!optimize || library || tests || session) {
        return Err(CliError::usage(
            "--profile-use requires --optimize on an application",
        ));
    }
    if explain && !optimize {
        return Err(CliError::usage(
            "--explain-optimizations requires --optimize",
        ));
    }
    if optimize && manual {
        return Err(CliError::usage(
            "--optimize cannot be combined with individual compiler passes",
        ));
    }
    if tests && (optimize || manual) {
        return Err(CliError::usage(
            "compiler passes cannot be combined with --tests",
        ));
    }
    if tests && library {
        return Err(CliError::usage("--tests cannot be combined with --lib"));
    }
    if core_output && tests {
        return Err(CliError::usage("--core cannot be combined with --tests"));
    }
    if session && !(library && core_output) {
        return Err(CliError::usage("--session requires --lib --core"));
    }
    let component_output = command == "build" && !core_output && !tests;
    let (root_project, web) =
        crate::web_project::resolve(Path::new("."), selected.as_deref(), host.as_deref())
            .map_err(project_error)?;
    strip |= root_project
        .manifest
        .host
        .as_ref()
        .is_some_and(|target| target.strip);
    if strip && split_debug {
        return Err(CliError::usage(
            "--split-debug conflicts with --strip or target strip",
        ));
    }
    if command == "clean" {
        return super::project_files::clean(&root_project);
    }
    if command == "lock" || command == "deps" {
        let graph = PackageGraph::declared(root_project).map_err(project_error)?;
        if command == "deps" {
            let lock = memobits_project::Lockfile::from_graph(&graph).map_err(project_error)?;
            if let Some(name) = why {
                return super::lockfile::why(&lock, &name).map(CommandOutcome::success);
            }
            let mut output = format!("Dependencies ({})\n", lock.dependencies.len());
            for edge in lock.dependencies {
                let _ = writeln!(
                    output,
                    "{}::{} -> {} {} ({})",
                    edge.parent.name,
                    edge.alias,
                    edge.target.name,
                    edge.target.version.as_deref().unwrap_or("-"),
                    edge.kind
                );
            }
            return Ok(CommandOutcome::success(output));
        }
        if lock_diff {
            return super::lockfile::diff(&graph).map(CommandOutcome::success);
        }
        if lock_check {
            super::lockfile::validate(&graph, true)?;
            return Ok(CommandOutcome::success("Lock file is current\n".into()));
        }
        super::lockfile::write(&graph)?;
        return Ok(CommandOutcome::success("Updated memobits.lock\n".into()));
    }
    let lock = (command == "build" || command == "check").then_some(locked);
    // Only consult trusted input after screening output aliases. Defer
    // destination and I/O errors to their original positions, so graph,
    // lock and resolution diagnostics still take precedence.
    let destination = cache_dir
        .as_deref()
        .map(|dir| {
            let path = output
                .clone()
                .unwrap_or_else(|| default_build_output(&root_project, library, component_output));
            check_cache_destination(dir, &path)
        })
        .transpose();
    let mut inputs = cache_dir
        .as_deref()
        .filter(|_| destination.is_ok())
        .map(super::build_cache::SyntaxInputs::open)
        .transpose();
    let mut syntax = inputs.as_mut().ok().and_then(Option::as_mut);
    let graph = PreparedGraph::load_cached(
        root_project,
        lock,
        syntax.as_deref_mut().map(|s| &mut s.exports),
    )?;
    let mut compilation = graph.compilation();
    let project = &compilation.project;
    if tests {
        include_external_dependency_closures(&mut compilation.binary_artifacts)?;
        // Keep the unstripped byte count in `check --tests`.
        let (bytes, count) = compile_tests(
            &compilation,
            false,
            strip && command != "check",
            function_names,
        )?;
        let test_target = crate::web_project::test_target(project, web, &bytes)?;
        if command == "check" {
            let output = format!(
                "Check passed: {}, {} bytes of Wasm validated; no artifact written\n",
                plural(count, "test"),
                bytes.len()
            );
            return Ok(CommandOutcome::success(output));
        }
        let output_path = output.unwrap_or_else(|| default_test_output(project));
        let bytes = super::publication::describe(
            &test_target,
            memobits_package_abi::artifact::Kind::Tests,
            &bytes,
            &compilation.binary_artifacts,
        )?;
        let size = publish_build(
            &output_path,
            &bytes,
            &compilation.binary_artifacts,
            split_debug,
        )?;
        let output = format!(
            "Built {}: {}, {} bytes\n",
            output_path.display(),
            plural(count, "test"),
            size
        );
        return Ok(CommandOutcome::success(output));
    }
    if command == "build" || command == "check" {
        include_external_dependency_closures(&mut compilation.binary_artifacts)?;
        validate_fixed_dependencies(!project.manifest.alloc(), &compilation.binary_artifacts)?;
    }
    if command == "resolve"
        || command == "analyze-project"
        || command == "ownership-project"
        || command == "build"
        || command == "check"
    {
        let target = if library {
            Target::Library
        } else {
            Target::Application
        };
        let mut result = match syntax {
            Some(cache) => cache
                .modules
                .resolve(&compilation, target, &Default::default()),
            None => memobits_compiler::resolve(&compilation, target),
        };
        print_warnings(&result.warnings, &result);
        if command == "analyze-project" && result.diagnostics.is_empty() {
            let mut diagnostics = memobits_analysis::check_resolved_types(project, &result);
            for module in result.modules.values() {
                diagnostics.extend(memobits_analysis::check_control_flow(&module.syntax));
            }
            result.diagnostics.extend(diagnostics);
        }
        if command == "ownership-project" && result.diagnostics.is_empty() {
            if let Err(errors) = memobits_compiler::check(project, &result) {
                result.diagnostics.extend(errors);
            }
        }
        if (command == "build" || command == "check") && result.diagnostics.is_empty() {
            let output_path = output
                .clone()
                .unwrap_or_else(|| default_build_output(project, library, component_output));
            let publish = |bytes: &[u8], export_count: usize| -> CliResult<CommandOutcome> {
                let linked = if component_output {
                    &[][..]
                } else {
                    &compilation.binary_artifacts
                };
                let size = publish_build(&output_path, bytes, linked, split_debug)?;
                let output = format!(
                    "Built {}: {} export(s), {} bytes\n",
                    output_path.display(),
                    export_count,
                    size
                );
                Ok(CommandOutcome::success(output))
            };
            let profile_revision = || {
                super::build_cache::revision_key(
                    project,
                    &result,
                    &compilation.binary_artifacts,
                    false,
                    [false; 10],
                    None,
                )
                .exact
            };
            if (training.is_some() || profile_path.is_some() || report_path.is_some())
                && !compilation.binary_artifacts.is_empty()
            {
                return Err(CliError::usage(
                    "profiling requires an application without binary dependencies",
                ));
            }
            destination?;
            let profile = profile_path
                .as_deref()
                .map(|path| {
                    super::profile::read(
                        path,
                        profile_revision(),
                        &output_path,
                        cache_dir.as_deref(),
                    )
                })
                .transpose()?;
            let mut cache = if let Some(syntax) = inputs? {
                let output_flags = [
                    component_output,
                    session,
                    strip,
                    fold,
                    prune,
                    inline,
                    fixed_indices,
                    return_copies,
                    optimize,
                    function_names,
                ];
                let key = super::build_cache::revision_key(
                    project,
                    &result,
                    &compilation.binary_artifacts,
                    library,
                    output_flags,
                    profile.as_ref().map(|p| p.digest),
                );
                let mut store = super::build_cache::Store::open(syntax, key, optimize)?;
                if let Some((bytes, exports)) = store.take_artifact() {
                    drop(store);
                    drop(result);
                    if explain {
                        eprintln!("Optimization: exact artifact hit, no rules rerun");
                    }
                    return publish(&bytes, exports);
                }
                Some(store)
            } else {
                None
            };
            let program = if let Some(program) = cache
                .as_mut()
                .and_then(|store| store.lower(project, &result))
            {
                program
            } else {
                memobits_compiler::lower(project, &result)
                    .map_err(|diagnostics| source_error(diagnostics, &result))?
            };
            let exports = build_exports(project, &result, &program, library)?;
            let options = backend_options(project, &program, &exports)?;
            if let Some(path) = report_path.as_deref() {
                return super::profile::report(path, profile_revision(), &program)
                    .map(CommandOutcome::success);
            }
            if let Some(path) = training.as_deref() {
                return super::profile::generate(
                    path,
                    profile_revision(),
                    &program,
                    exports["main"],
                    &options,
                )
                .map(CommandOutcome::success);
            }
            if profile
                .as_ref()
                .is_some_and(|p| p.counts.len() != program.functions.len())
            {
                return Err(CliError::export(
                    "execution profile function count mismatch",
                ));
            }
            // Core emission needs source IDs, paths and text for diagnostics
            // and traps. Component adapters still inspect nominal declarations.
            // Cache keys, exports and profile revisions are already resolved.
            if !component_output {
                for module in result.modules.values_mut() {
                    module.syntax.items = Vec::new();
                    module.qualified_overrides.clear();
                }
                result.symbols = Default::default();
                result.module_imports.clear();
                result.module_preludes.clear();
                result.module_namespaces.clear();
                result.module_packages.clear();
                result.binary_imports.clear();
            }
            let mut passes = memobits_compiler::passes::select_scalar(&program, fold, prune);
            if inline && memobits_compiler::passes::has_inline_candidate(&program) {
                passes.push(memobits_compiler::passes::inline_comparisons);
            }
            if fixed_indices
                && (!passes.is_empty() || memobits_compiler::passes::has_fixed_index(&program))
            {
                passes.push(memobits_compiler::passes::fixed_indices);
            }
            if return_copies
                && (!passes.is_empty() || memobits_compiler::passes::has_return_copy(&program))
            {
                passes.push(memobits_compiler::passes::return_copies);
            }
            let roots = if session {
                if !compilation.binary_artifacts.is_empty() {
                    return Err(CliError::export("sessions cannot import binary packages"));
                }
                memobits_compiler::Output::Session(&exports)
            } else if library {
                memobits_compiler::Output::Library(&exports)
            } else {
                memobits_compiler::Output::Application(exports["main"])
            };
            // Persist only pre-pass semantic evidence. Wasm caching sees the
            // verified revision after the last selected transformation.
            let mut local_cache = memobits_wasm::BodyCache::default();
            let (mut bodies, plans) = match cache.as_mut() {
                Some(store) => (Some(&mut store.bodies), store.plans.as_mut()),
                None => (None, None),
            };
            if function_names {
                bodies
                    .get_or_insert(&mut local_cache)
                    .set_function_names(true);
            }
            let bytes = super::compiler::emit_with_locations(
                &program,
                roots,
                &options,
                &result,
                super::compiler::EmissionTarget {
                    component: component_output,
                    strip,
                },
                if optimize {
                    super::compiler::EmissionPolicy::Optimized {
                        explain,
                        profile: profile.as_ref().map(|p| p.counts.as_slice()),
                        plans,
                    }
                } else {
                    super::compiler::EmissionPolicy::Manual(&passes)
                },
                bodies,
            )?;
            memobits_diagnostics::compiler_phase!(Package);
            let bytes = if session {
                super::session::attach(bytes, &program, &exports)?
            } else {
                bytes
            };
            let (mut bytes, export_count) = if component_output {
                let function = &program.functions[exports
                    .values()
                    .next()
                    .ok_or_else(|| CliError::export("component requires an exported function"))?
                    .0 as usize];
                let component_error = |error: component::ComponentError| {
                    let mut diag = Diagnostic::new(
                        DiagnosticCode::new(Category::Project, 6).expect("static PE code"),
                        Severity::Error,
                        error.message,
                    );
                    diag.span = Some(error.spans.first().copied().unwrap_or(function.span));
                    for span in error.spans.iter().skip(1) {
                        diag = diag.with_label(*span, "other conflicting declaration");
                    }
                    source_error(vec![diag], &result)
                };
                component::encode(
                    &bytes,
                    &program,
                    &result,
                    &exports,
                    library,
                    project,
                    &compilation.binary_artifacts,
                )
                .map_err(component_error)?
            } else {
                (bytes, exports.len())
            };
            if !component_output {
                for dependency in compilation
                    .binary_artifacts
                    .iter()
                    .filter(|dependency| !dependency.external)
                {
                    bytes = memobits_package_abi::append_bundled_dependency(
                        &bytes,
                        &dependency.wasm_module,
                        &dependency.selected_exports,
                        &dependency.bytes,
                    )
                    .map_err(|error| CliError::export(error.to_string()))?;
                }
            }
            if library && !component_output && !session {
                if let Some(interface) = package_interface(project, &program, &exports)? {
                    bytes = interface
                        .append_to_wasm(&bytes)
                        .map_err(|error| CliError::export(error.to_string()))?;
                    interface
                        .validate_wasm(&bytes)
                        .map_err(|error| CliError::export(error.to_string()))?;
                }
            }
            if command == "check" {
                // `check` covers the whole project: every module (reachable
                // from the roots or not) and every test. `build` only
                // compiles what the root reaches and ignores tests.
                let (bytes, _) = compile_tests(&compilation, false, false, false)?;
                crate::web_project::test_target(project, web, &bytes)?;
            }
            if command == "check" {
                let output = format!(
                    "Check passed: {} export(s), {} bytes of Wasm validated; no artifact written\n",
                    exports.len(),
                    bytes.len()
                );
                return Ok(CommandOutcome::success(output));
            }
            use memobits_package_abi::artifact::Kind;
            bytes = super::publication::describe(
                project,
                if library {
                    Kind::Library
                } else {
                    Kind::Application
                },
                &bytes,
                if component_output {
                    &[]
                } else {
                    &compilation.binary_artifacts
                },
            )?;
            // Cache encoding needs checked IR, publication only the finished
            // artifact and its dependency graph. Release earlier stages here.
            drop(result);
            if let Some(store) = cache {
                store.commit(&bytes, export_count, &program)?;
            }
            drop(program);
            return publish(&bytes, export_count);
        }
        if !result.diagnostics.is_empty() {
            return Err(source_error(result.diagnostics.clone(), &result));
        }
        let target_name = if library {
            "library exports"
        } else {
            "application entry"
        };
        if command == "analyze-project" {
            let output = format!(
                "Project analysis passed: {target_name} ({} reachable modules; ownership not checked)\n",
                result.modules.len()
            );
            return Ok(CommandOutcome::success(output));
        }
        if command == "ownership-project" {
            let output = format!(
                "Ownership project check passed: {target_name} ({} reachable modules; supported moves, loans and aggregate access checked; complete language safety not established)\n",
                result.modules.len()
            );
            return Ok(CommandOutcome::success(output));
        }
        let mut output = format!(
            "Resolved {target_name}: {} reachable module(s) (names checked; further semantics, types, and ownership not checked)\n",
            result.modules.len()
        );
        for (name, module) in result.modules {
            let relative = module
                .path
                .strip_prefix(&project.source_root)
                .unwrap_or(&module.path);
            let _ = writeln!(output, "  {name} -> {}", relative.display());
        }
        return Ok(CommandOutcome::success(output));
    }
    let manifest = &project.manifest;
    let mut output = format!(
        "Manifest: {}\nPackage: {}\n",
        project.manifest_path.display(),
        manifest.package.name
    );
    if let Some(host) = &manifest.host {
        let _ = writeln!(
            output,
            "Host profile: {}{}",
            host.profile.as_deref().unwrap_or("<missing>"),
            if host.permissions.required.is_empty() && host.permissions.optional.is_empty() {
                " (import-free)"
            } else {
                ""
            }
        );
        for (label, names) in [
            ("Required", &host.permissions.required),
            ("Optional", &host.permissions.optional),
        ] {
            if !names.is_empty() {
                let _ = writeln!(output, "{label} capabilities: {}", names.join(", "));
            }
        }
    }
    if let Some(version) = &manifest.package.version {
        let _ = writeln!(output, "Version: {version}");
    }
    if let Some(entry) = &manifest.package.entry {
        let _ = writeln!(output, "Entry: {entry}");
    }
    let _ = writeln!(output, "Source root: {}", project.source_root.display());
    for (title, entries) in [
        ("Exports", &manifest.export),
        ("Prelude", &manifest.prelude),
    ] {
        let _ = writeln!(output, "{title} ({}):", entries.len());
        for (alias, target) in entries {
            let _ = writeln!(output, "  {alias} -> {target}");
        }
    }
    let _ = writeln!(output, "Dependencies ({}):", manifest.dependencies.len());
    for (name, dependency) in &manifest.dependencies {
        let kind = match dependency.kind {
            DependencyKind::Source => "source",
            DependencyKind::Binary => "binary",
        };
        let _ = writeln!(
            output,
            "  {name}: type={kind}, path={:?}, import={:?}, external={}",
            dependency.src, dependency.import, dependency.external
        );
    }
    let _ = writeln!(output, "Modules ({}):", project.modules.len());
    for module in &project.modules {
        let relative = module
            .path
            .strip_prefix(&project.source_root)
            .unwrap_or(&module.path);
        let _ = writeln!(output, "  {} -> {}", module.name, relative.display());
    }
    Ok(CommandOutcome::success(output))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn project_argument_conflicts_remain_typed_usage_errors() {
        for (flags, message) in [
            (
                ["--tests", "--lib"],
                "--tests cannot be combined with --lib",
            ),
            (
                ["--core", "--tests"],
                "--core cannot be combined with --tests",
            ),
        ] {
            let error =
                project_command("build".into(), flags.into_iter().map(OsString::from)).unwrap_err();
            assert_eq!(error, CliError::usage(message));
        }
    }
}
