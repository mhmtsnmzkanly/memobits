use std::{env, path::PathBuf};

fn main() -> Result<(), String> {
    let path = PathBuf::from(env::args_os().nth(1).ok_or("expected a Wasm path")?);
    let descriptor = memobits_runner::web_descriptor(&path).map_err(|e| e.to_string())?;
    println!("{descriptor}");
    Ok(())
}
