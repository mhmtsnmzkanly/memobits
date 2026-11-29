use super::compiler::{backend_options, build_exports, compile_with_locations};
use super::diagnostics::{
    diagnostic, print_warnings, project_error, render_source_diagnostics, runtime_error,
};
use super::{help, host_capabilities, FuelArgs};
use memobits_ir::{Primitive, Type};
use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use std::{ffi::OsString, fs, path::PathBuf};

fn display_run_value(value: memobits_runtime::RunValue, ty: Option<&Type>) -> String {
    use memobits_runtime::RunValue;
    match (value, ty) {
        (RunValue::Outcome(outcome), _) => outcome.to_string(),
        (RunValue::Option(Some(value)), _) => format!("Some({value})"),
        (RunValue::Option(None), _) | (RunValue::NestedOption(None), _) => "None".into(),
        (RunValue::NestedOption(Some(None)), _) => "Some(None)".into(),
        (RunValue::NestedOption(Some(Some(value))), _) => format!("Some(Some({value}))"),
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
        (RunValue::I32(value), _) => format!("i32({value})"),
        (RunValue::I64(value), _) => format!("i64({value})"),
        (RunValue::F32(value), _) => format!("f32({value:?})"),
        (RunValue::F64(value), _) => format!("f64({value:?})"),
    }
}

pub(super) fn run_command(arguments: Vec<OsString>, exec: bool) -> Result<String, String> {
    if arguments
        .first()
        .is_some_and(|arg| arg == "--help" || arg == "-h")
    {
        if arguments.len() != 1 {
            return Err(diagnostic(4, "unexpected arguments after --help"));
        }
        return Ok(help());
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
            if arg == "--help" || arg == "-h" {
                if args.next().is_some() {
                    return Err(diagnostic(4, "unexpected arguments after --help"));
                }
                return Ok(help());
            }
            if fuel.take(&arg, &mut args)? {
                continue;
            }
            if arg == "--project" {
                if selected.is_some() {
                    return Err(diagnostic(4, "--project may only be specified once"));
                }
                selected = Some(
                    args.next()
                        .filter(|value| {
                            !value.is_empty() && !value.to_string_lossy().starts_with('-')
                        })
                        .map(PathBuf::from)
                        .ok_or_else(|| diagnostic(4, "--project requires a manifest path"))?,
                );
                continue;
            }
            if arg != "--entry" {
                return Err(diagnostic(
                    4,
                    format!(
                        "unexpected run argument '{}'; artifact mode accepts only --entry, --project, --fuel, and --no-fuel-limit",
                        arg.to_string_lossy()
                    ),
                ));
            }
            if explicit_entry {
                return Err(diagnostic(4, "--entry may only be specified once"));
            }
            entry = args
                .next()
                .filter(|value| !value.is_empty() && !value.to_string_lossy().starts_with('-'))
                .map(|value| value.to_string_lossy().into_owned())
                .ok_or_else(|| diagnostic(4, "--entry requires an export name"))?;
            explicit_entry = true;
        }
        let run_options = fuel.options()?;
        let project = selected
            .as_deref()
            .map(|path| Project::load(".", Some(path)).map_err(project_error))
            .transpose()?;
        let capabilities = host_capabilities(project.as_ref());
        let bytes = fs::read(&wasm_path)
            .map_err(|error| diagnostic(1, format!("{}: {error}", wasm_path.display())))?;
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
        return Ok(format!("Result: {}\n", display_run_value(value, None)));
    }

    if exec {
        return Err(diagnostic(4, "exec requires a core Wasm artifact path"));
    }
    let mut selected = None;
    let mut fuel = FuelArgs::default();
    let mut args = arguments.into_iter();
    while let Some(arg) = args.next() {
        if arg == "--help" || arg == "-h" {
            if args.next().is_some() {
                return Err(diagnostic(4, "unexpected arguments after --help"));
            }
            return Ok(help());
        }
        if fuel.take(&arg, &mut args)? {
            continue;
        }
        if arg != "--project" {
            return Err(diagnostic(
                4,
                format!(
                    "source run accepts only --project, --fuel, and --no-fuel-limit, found '{}'",
                    arg.to_string_lossy()
                ),
            ));
        }
        if selected.is_some() {
            return Err(diagnostic(4, "--project may only be specified once"));
        }
        selected = Some(
            args.next()
                .filter(|value| !value.is_empty() && !value.to_string_lossy().starts_with('-'))
                .map(PathBuf::from)
                .ok_or_else(|| diagnostic(4, "--project requires a manifest path"))?,
        );
    }
    let run_options = fuel.options()?;
    let project = Project::load(".", selected.as_deref()).map_err(project_error)?;
    let resolution = resolve(&project, Target::Application);
    print_warnings(&resolution.warnings, &resolution);
    if !resolution.diagnostics.is_empty() {
        return Err(render_source_diagnostics(
            &resolution.diagnostics,
            &resolution,
        ));
    }
    let program = memobits_analysis::lower_resolved(&project, &resolution)
        .map_err(|diagnostics| render_source_diagnostics(&diagnostics, &resolution))?;
    let exports = build_exports(&project, &resolution, &program, false)?;
    let entry = exports["main"];
    let result_type = program.functions[entry.0 as usize]
        .signature
        .result
        .as_ref();
    let options = backend_options(&project);
    let bytes = compile_with_locations(&program, &exports, &options, &resolution, false)?;
    let capabilities = host_capabilities(Some(&project));
    let value =
        memobits_runtime::run_with_capabilities(&bytes, "main", &run_options, &capabilities)
            .map_err(runtime_error)?;
    Ok(format!(
        "Result: {}\n",
        display_run_value(value, Some(result_type))
    ))
}
