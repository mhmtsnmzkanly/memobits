use support::{assert_example_runs_in_both_modes, err, run_both, wasm_exports, Fixture};

mod common;

#[path = "cli_cases/analysis.rs"]
mod analysis;

#[path = "cli_cases/arguments.rs"]
mod arguments;

#[path = "cli_cases/arrays.rs"]
mod arrays;

#[path = "cli_cases/commands.rs"]
mod commands;

#[path = "cli_cases/components.rs"]
mod components;

#[path = "cli_cases/examples.rs"]
mod examples;

#[path = "cli_cases/engines.rs"]
mod engines;

#[path = "cli_cases/extensions.rs"]
mod extensions;

#[path = "cli_cases/generics.rs"]
mod generics;

#[path = "cli_cases/lists.rs"]
mod lists;

#[path = "cli_cases/memory.rs"]
mod memory;

#[path = "cli_cases/numeric.rs"]
mod numeric;

#[path = "cli_cases/operators.rs"]
mod operators;

#[path = "cli_cases/options.rs"]
mod options;

#[path = "cli_cases/outcomes.rs"]
mod outcomes;

#[path = "cli_cases/ownership.rs"]
mod ownership;

#[path = "cli_cases/project.rs"]
mod project;

#[path = "cli_cases/strings.rs"]
mod strings;

#[path = "cli_cases/structs.rs"]
mod structs;

#[path = "cli_cases/support.rs"]
mod support;

#[path = "cli_cases/tuples.rs"]
mod tuples;
