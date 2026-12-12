use super::args::{ensure_help_end, ensure_unique, is_help, take_project, take_value, FuelArgs};
use super::artifacts::{
    include_external_dependency_closures, load_external_dependencies, read_bytes,
    validate_fixed_dependencies,
};
use super::compiler::{backend_options, build_exports, compile_with_locations};
use super::diagnostics::{print_warnings, project_error, runtime_error, source_error};
use super::errors::{CliError, CliResult};
use super::external_sources::ExternalSourceBuilds;
use super::outcome::CommandOutcome;
use super::{help, host_capabilities};
use memobits_ir::{Primitive, Type};
use memobits_project::{PackageGraph, Project};
use memobits_resolve::{resolve_packages, Target};
use std::{ffi::OsString, path::PathBuf};

fn display_run_value(value: memobits_runtime::RunValue, ty: Option<&Type>) -> String {
    use memobits_runtime::RunValue;
    match (value, ty) {
        (RunValue::Outcome(outcome), _) => outcome.to_string(),
        (RunValue::Option(Some(value)), _) => format!("Some({value})"),
        (RunValue::Option(None), _) | (RunValue::NestedOption(None), _) => "None".into(),
        (RunValue::NestedOption(Some(None)), _) => "Some(None)".into(),
        (RunValue::NestedOption(Some(Some(value))), _) => format!("Some(Some({value}))"),
        (RunValue::DeepOption { some_depth, value }, _) => {
            let inner = value.map_or_else(|| "None".to_owned(), |value| value.to_string());
            format!(
                "{}{}{}",
                "Some(".repeat(some_depth.into()),
                inner,
                ")".repeat(some_depth.into())
            )
        }
        (RunValue::Unit, _) | (RunValue::I32(_), Some(Type::Primitive(Primitive::Unit))) => {
            "Unit".into()
        }
        (RunValue::I32(value), Some(Type::Primitive(Primitive::Bool))) => {
            format!("bool({})", value != 0)
        }
        (RunValue::I32(value), Some(Type::Primitive(Primitive::I8))) => {
            format!("i8({})", value as i8)
        }
        (RunValue::I32(value), Some(Type::Primitive(Primitive::I16))) => {
            format!("i16({})", value as i16)
        }
        (RunValue::I32(value), Some(Type::Primitive(Primitive::U8))) => {
            format!("u8({})", value as u8)
        }
        (RunValue::I32(value), Some(Type::Primitive(Primitive::U16))) => {
            format!("u16({})", value as u16)
        }
        (RunValue::I32(value), Some(Type::Primitive(Primitive::U32))) => {
            format!("u32({})", value as u32)
        }
        (RunValue::I64(value), Some(Type::Primitive(Primitive::I64))) => {
            format!("i64({value})")
        }
        (RunValue::I64(value), Some(Type::Primitive(Primitive::U64))) => {
            format!("u64({})", value as u64)
        }
        (RunValue::F32(value), Some(Type::Primitive(Primitive::F32))) => {
            format!("f32({value:?})")
        }
        (RunValue::F64(value), Some(Type::Primitive(Primitive::F64))) => {
            format!("f64({value:?})")
        }
        (RunValue::String(value), _) => format!("String({value:?})"),
        (RunValue::I32(value), _) => format!("i32({value})"),
        (RunValue::I64(value), _) => format!("i64({value})"),
        (RunValue::F32(value), _) => format!("f32({value:?})"),
        (RunValue::F64(value), _) => format!("f64({value:?})"),
    }
}

pub(super) fn run_command(arguments: Vec<OsString>, exec: bool) -> CliResult<CommandOutcome> {
    if arguments.first().is_some_and(|arg| is_help(arg)) {
        ensure_help_end(arguments.len() != 1)?;
        return Ok(CommandOutcome::success(help()));
    }
    if arguments
        .first()
        .is_some_and(|arg| !arg.to_string_lossy().starts_with('-'))
    {
        let wasm_path = PathBuf::from(&arguments[0]);
        let mut entry = "main".to_owned();
        let mut explicit_entry = false;
        let mut selected = None;
        let mut fuel = FuelArgs::default();
        let mut args = arguments.into_iter().skip(1);
        while let Some(arg) = args.next() {
            if is_help(&arg) {
                ensure_help_end(args.next().is_some())?;
                return Ok(CommandOutcome::success(help()));
            }
            if fuel.take(&arg, &mut args)? {
                continue;
            }
            if arg == "--project" {
                take_project(&mut selected, &mut args)?;
                continue;
            }
            if arg != "--entry" {
                return Err(CliError::usage(format!(
                    "unexpected run argument '{}'; artifact mode accepts only --entry, --project, --fuel, and --no-fuel-limit",
                    arg.to_string_lossy()
                )));
            }
            ensure_unique(explicit_entry, "--entry")?;
            entry = take_value(&mut args, "--entry requires an export name")?
                .to_string_lossy()
                .into_owned();
            explicit_entry = true;
        }
        let run_options = fuel.options()?;
        let project = selected
            .as_deref()
            .map(|path| Project::load(".", Some(path)).map_err(project_error))
            .transpose()?;
        let capabilities = host_capabilities(project.as_ref());
        let mut bytes = read_bytes(&wasm_path)?;
        if bytes.starts_with(b"\0asm\x01\0\0\0") {
            for dependency in load_external_dependencies(&wasm_path)? {
                bytes = memobits_package_abi::append_bundled_dependency(
                    &bytes,
                    &dependency.module,
                    &dependency.exports,
                    &dependency.wasm,
                )
                .map_err(|error| CliError::export(error.to_string()))?;
            }
        }
        #[cfg(feature = "wasmtime")]
        let result = if exec {
            memobits_runtime::exec_with_capabilities(&bytes, &entry, &run_options, &capabilities)
        } else {
            memobits_runtime::run_with_capabilities(&bytes, &entry, &run_options, &capabilities)
        };
        #[cfg(not(feature = "wasmtime"))]
        let result =
            memobits_runtime::run_with_capabilities(&bytes, &entry, &run_options, &capabilities);
        let value = result.map_err(runtime_error)?;
        let output = format!("Result: {}\n", display_run_value(value, None));
        return Ok(CommandOutcome::success(output));
    }

    if exec {
        return Err(CliError::usage("exec requires a core Wasm artifact path"));
    }
    let mut selected = None;
    let mut fuel = FuelArgs::default();
    let mut locked = false;
    let mut args = arguments.into_iter();
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandOutcome::success(help()));
        }
        if fuel.take(&arg, &mut args)? {
            continue;
        }
        if arg == "--locked" {
            super::args::set_flag(&mut locked, "--locked")?;
            continue;
        }
        if arg != "--project" {
            return Err(CliError::usage(format!(
                "source run accepts only --project, --locked, --fuel, and --no-fuel-limit, found '{}'",
                arg.to_string_lossy()
            )));
        }
        take_project(&mut selected, &mut args)?;
    }
    let run_options = fuel.options()?;
    let root_project = Project::load(".", selected.as_deref()).map_err(project_error)?;
    let _external_source_builds = ExternalSourceBuilds::prepare(&root_project)?;
    let graph = PackageGraph::load_with_external_source_artifacts(
        root_project,
        _external_source_builds.artifacts(),
    )
    .map_err(project_error)?;
    super::lockfile::validate(&graph, locked)?;
    let mut compilation = graph.compilation();
    include_external_dependency_closures(&mut compilation.binary_artifacts)?;
    validate_fixed_dependencies(
        !compilation.project.manifest.alloc(),
        &compilation.binary_artifacts,
    )?;
    let project = &compilation.project;
    let resolution = resolve_packages(&compilation, Target::Application);
    print_warnings(&resolution.warnings, &resolution);
    if !resolution.diagnostics.is_empty() {
        return Err(source_error(resolution.diagnostics.clone(), &resolution));
    }
    let program = memobits_analysis::lower_resolved_for_check(
        project,
        &resolution,
        memobits_ownership::check_ownership,
    )
    .map_err(|diagnostics| source_error(diagnostics, &resolution))?;
    let exports = build_exports(project, &resolution, &program, false)?;
    let entry = exports["main"];
    let result_type = program.functions[entry.0 as usize]
        .signature
        .result
        .as_ref();
    let options = backend_options(project, &program, &exports)?;
    let mut bytes =
        compile_with_locations(&program, &exports, &options, &resolution, false, false)?;
    for dependency in compilation.binary_artifacts.iter() {
        bytes = memobits_package_abi::append_bundled_dependency(
            &bytes,
            &dependency.wasm_module,
            &dependency.selected_exports,
            &dependency.bytes,
        )
        .map_err(|error| CliError::export(error.to_string()))?;
    }
    let capabilities = host_capabilities(Some(project));
    let value =
        memobits_runtime::run_with_capabilities(&bytes, "main", &run_options, &capabilities)
            .map_err(runtime_error)?;
    let output = format!("Result: {}\n", display_run_value(value, Some(result_type)));
    Ok(CommandOutcome::success(output))
}
