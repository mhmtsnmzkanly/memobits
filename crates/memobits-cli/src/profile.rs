//! Private, revision-bound execution evidence. Counts influence costs only.
use super::errors::{CliError, CliResult};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::Path,
};

const MAGIC: &[u8; 8] = b"MBPROF01";
const MAX_FUNCTIONS: usize = 250_000;
const HEADER: usize = MAGIC.len() + 32;
const MAX_BYTES: usize = HEADER + MAX_FUNCTIONS * 8 + 32;

pub(super) struct Profile {
    pub digest: [u8; 32],
    pub counts: Vec<u64>,
}

pub(super) fn generate(
    path: &Path,
    revision: [u8; 32],
    program: &memobits_ir::Program,
    entry: memobits_ir::FunctionId,
    options: &memobits_wasm::CompileOptions,
) -> CliResult<String> {
    if program.functions.len() > MAX_FUNCTIONS {
        return Err(CliError::export("too many functions for training"));
    }
    let counts = super::training::collect(program, entry, options).map_err(CliError::export)?;
    let mut bytes = Vec::with_capacity(HEADER + counts.len() * 8 + 32);
    bytes.extend(MAGIC);
    bytes.extend(revision);
    for n in &counts {
        bytes.extend(n.to_le_bytes());
    }
    bytes.extend(Sha256::digest(&bytes));
    // Never replace user files, even via a pre-existing symlink.
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| CliError::file(path.display(), e))?;
    if let Err(e) = file.write_all(&bytes).and_then(|_| file.sync_all()) {
        drop(file);
        let _ = fs::remove_file(path);
        return Err(CliError::file(path.display(), e));
    }
    Ok(format!(
        "Profiled {}/{} functions in {}\n",
        counts.iter().filter(|&&v| v != 0).count(),
        counts.len(),
        path.display()
    ))
}

fn checked_profile(path: &Path, revision: [u8; 32]) -> CliResult<Profile> {
    let io = |e| CliError::file(path.display(), e);
    let invalid = || CliError::export("invalid or damaged execution profile");
    let meta = fs::symlink_metadata(path).map_err(io)?;
    if !meta.is_file() || meta.len() > MAX_BYTES as u64 {
        return Err(invalid());
    }
    let mut bytes = Vec::new();
    File::open(path)
        .map_err(io)?
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(io)?;
    if !(HEADER + 8 + 32..=MAX_BYTES).contains(&bytes.len())
        || !bytes.starts_with(MAGIC)
        || !(bytes.len() - HEADER - 32).is_multiple_of(8)
    {
        return Err(invalid());
    }
    let (payload, checksum) = bytes.split_at(bytes.len() - 32);
    let digest: [u8; 32] = Sha256::digest(payload).into();
    if digest != checksum {
        return Err(invalid());
    }
    if payload[MAGIC.len()..HEADER] != revision {
        return Err(CliError::export(
            "stale profile: regenerate for this project and compiler",
        ));
    }
    let counts = payload[HEADER..]
        .as_chunks::<8>()
        .0
        .iter()
        .map(|s| u64::from_le_bytes(*s))
        .collect();
    Ok(Profile { digest, counts })
}

pub(super) fn read(
    path: &Path,
    revision: [u8; 32],
    output: &Path,
    cache: Option<&Path>,
) -> CliResult<Profile> {
    let profile = checked_profile(path, revision)?;
    let io = |e| CliError::file(path.display(), e);
    let source = path.canonicalize().map_err(io)?;
    let mut destinations = vec![
        output.to_owned(),
        output.with_extension("json"),
        output.with_extension("wit"),
        super::artifacts::dependency_directory(output),
        super::artifacts::debug_path(output),
    ];
    if let Some(dir) = cache {
        destinations.push(dir.join(super::build_cache::FILE));
    }
    // Match publication's parent creation before resolving aliases such as
    // missing/../profile. A failed lookup before creation is not evidence
    // that the destination is distinct.
    for dir in [output.parent(), cache].into_iter().flatten() {
        if !dir.as_os_str().is_empty() {
            fs::create_dir_all(dir).map_err(|e| CliError::file(dir.display(), e))?;
        }
    }
    if destinations
        .iter()
        .any(|p| p.canonicalize().is_ok_and(|p| source.starts_with(p)))
    {
        return Err(CliError::usage(
            "profile conflicts with build output or cache",
        ));
    }
    Ok(profile)
}

/// Resolve counters against the exact original function order. This path
/// neither executes the guest nor prepares an output directory.
pub(super) fn report(
    path: &Path,
    revision: [u8; 32],
    program: &memobits_ir::Program,
) -> CliResult<String> {
    let profile = checked_profile(path, revision)?;
    if profile.counts.len() != program.functions.len() {
        return Err(CliError::export(
            "execution profile function count mismatch",
        ));
    }
    let mut order: Vec<_> = (0..profile.counts.len()).collect();
    order.sort_unstable_by_key(|&i| (std::cmp::Reverse(profile.counts[i]), i));
    let mut output = String::from("{\"functions\":[");
    for (rank, i) in order.into_iter().enumerate() {
        if rank != 0 {
            output.push(',');
        }
        let f = &program.functions[i];
        output.push_str(
            &serde_json::json!({
                "index": i,
                "package": f.path.package,
                "module": f.path.module,
                "name": f.path.name,
                "calls": profile.counts[i].to_string(),
                "source_id": f.span.source.0,
                "start": f.span.start,
                "end": f.span.end,
            })
            .to_string(),
        );
    }
    output.push_str("]}\n");
    Ok(output)
}
