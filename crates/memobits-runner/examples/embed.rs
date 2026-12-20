//! Run the optional-console example with an application-owned reporter.
use memobits_runner::{display_run_value, Engine, Launch, Registry, RunOptions, Scalar, Value};
use std::{
    path::PathBuf,
    sync::{Arc, Mutex},
};

fn main() -> Result<(), String> {
    let path = PathBuf::from(
        std::env::args_os()
            .nth(1)
            .ok_or("expected an artifact path")?,
    );
    let records = Arc::new(Mutex::new(Vec::new()));
    let sink = records.clone();
    let mut registry = Registry::default();
    registry.register("record", &[Scalar::I32], None, move |args| {
        let [Value::I32(count)] = args else {
            return Err("expected an i32 count".into());
        };
        sink.lock()
            .map_err(|_| "reporter unavailable")?
            .push(*count);
        Ok(None)
    })?;
    let value = Launch::default()
        .with_custom(registry)
        .run(&path, "main", Engine::Interpreter, &RunOptions::default())
        .map_err(|err| err.to_string())?;
    let recorded = records.lock().map_err(|_| "reporter unavailable")?;
    println!(
        "Recorded {:?}, returned {}",
        *recorded,
        display_run_value(value)
    );
    Ok(())
}
