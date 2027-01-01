//! Wasm function body and instruction emission.
use super::*;

mod arithmetic;
mod bulk;
mod cleanup;
mod compact;
pub(crate) use compact::EmissionScratch;
mod control;
mod function;
mod instructions;
mod memory;
mod operands;
mod strings;

pub(crate) use arithmetic::*;
pub(crate) use cleanup::*;
pub(crate) use control::*;
pub(crate) use function::*;
pub(crate) use instructions::*;
pub(crate) use memory::*;
pub(crate) use operands::*;
pub(crate) use strings::*;
