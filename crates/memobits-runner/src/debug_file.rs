//! Detached checked-trap locations. No section ids, offsets or Wasm code
//! come from the debug file. Module order comes from the artifact itself.
use crate::{LoadError, LoadResult};
use memobits_runtime::{with_custom_section, without_custom_section, TrapTable, TRAP_SECTION};
use sha2::{Digest, Sha256};
use std::{fs, io::Read, path::Path};
use wasmparser::{Chunk, Parser, Payload};

pub const MAX_BYTES: usize = 16 * 1024 * 1024;
const MAGIC: &[u8; 8] = b"MBDEBUG\x01";
const HEADER: usize = MAGIC.len() + 32;
const CHECKSUM: usize = 32;

fn invalid() -> LoadError {
    LoadError::export("invalid debug file or trap location table")
}

fn malformed() -> LoadError {
    LoadError::export("malformed Wasm in debug file operation")
}

pub fn read(path: &Path) -> LoadResult<Vec<u8>> {
    let file_error = |e| LoadError::file(path.display(), e);
    let meta = fs::symlink_metadata(path).map_err(file_error)?;
    if !meta.is_file() || meta.len() > MAX_BYTES as u64 {
        return Err(LoadError::export(
            "expected a regular debug file of at most 16 MiB",
        ));
    }
    let mut bytes = Vec::new();
    fs::File::open(path)
        .map_err(file_error)?
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(file_error)?;
    if bytes.len() > MAX_BYTES {
        return Err(invalid());
    }
    Ok(bytes)
}

fn validate_table(data: &[u8]) -> LoadResult<()> {
    // TrapTable::decode recovers malformed records as blank slots. Bound
    // allocation before decoding, then require a canonical round trip.
    if data.len() > MAX_BYTES || data.iter().filter(|&&b| b == b'\n').count() > 262_145 {
        return Err(invalid());
    }
    let table = TrapTable::decode(data).ok_or_else(invalid)?;
    if table.encode() != data {
        return Err(invalid());
    }
    for loc in table.locations {
        if loc.line == 0
            && loc.column == 0
            && loc.width == 1
            && loc.text.is_empty()
            && loc.file.is_empty()
        {
            continue; // Compiler placeholder for a site without a source span.
        }
        let len = loc.text.chars().count() as u32;
        if loc.line == 0
            || loc.file.is_empty()
            || loc.column == 0
            || loc.column > len + 1
            || loc.width == 0
            || loc.width > (len + 1 - loc.column).max(1)
            || loc.width > 65536
            || loc.column > 65536
            || loc
                .file
                .chars()
                .chain(loc.text.chars())
                .any(char::is_control)
        {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Rewrite only embedded Core modules. Preserve even non-minimal section
/// lengths on unaffected sections. Nested components have independent framing.
fn rewrite(
    wasm: &[u8],
    depth: usize,
    core: &mut impl FnMut(&[u8], Option<&[u8]>) -> LoadResult<Vec<u8>>,
) -> LoadResult<Vec<u8>> {
    if Parser::is_core_wasm(wasm) {
        let mut traps = None;
        for item in Parser::new(0).parse_all(wasm) {
            if let Payload::CustomSection(section) = item.map_err(|_| malformed())? {
                if section.name() == TRAP_SECTION && traps.replace(section.data()).is_some() {
                    return Err(invalid());
                }
            }
        }
        return core(wasm, traps);
    }
    if depth >= 32 || !Parser::is_component(wasm) {
        return Err(malformed());
    }
    let mut parser = Parser::new(0);
    let mut out = Vec::new();
    let mut rest = wasm;
    loop {
        let Chunk::Parsed { payload, consumed } =
            parser.parse(rest, true).map_err(|_| malformed())?
        else {
            return Err(malformed());
        };
        let (header, tail) = rest.split_at(consumed);
        rest = tail;
        let range = match payload {
            Payload::End(_) => return Ok(out),
            Payload::ModuleSection {
                unchecked_range, ..
            }
            | Payload::ComponentSection {
                unchecked_range, ..
            } => unchecked_range,
            _ => {
                out.extend_from_slice(header);
                continue;
            }
        };
        let start = usize::try_from(range.start).map_err(|_| malformed())?;
        let end = usize::try_from(range.end).map_err(|_| malformed())?;
        let child = wasm.get(start..end).ok_or_else(malformed)?;
        if (header[0] == 1 && !Parser::is_core_wasm(child))
            || (header[0] == 4 && !Parser::is_component(child))
        {
            return Err(malformed());
        }
        rest = rest.get(child.len()..).ok_or_else(malformed)?;
        let changed = rewrite(child, depth + 1, core)?;
        if changed.len() == child.len() {
            out.extend_from_slice(header);
        } else {
            out.push(header[0]);
            let mut len = u32::try_from(changed.len()).map_err(|_| malformed())?;
            while len >= 128 {
                out.push(len as u8 | 128);
                len >>= 7;
            }
            out.push(len as u8);
        }
        out.extend_from_slice(&changed);
    }
}

/// Return the publishable Wasm and its versioned location file. A zero-length
/// record denotes a Core module that did not contain a trap table.
pub fn split(wasm: &[u8]) -> LoadResult<(Vec<u8>, Vec<u8>)> {
    let mut bytes = MAGIC.to_vec();
    bytes.resize(HEADER, 0);
    let stripped = rewrite(wasm, 0, &mut |module, traps| {
        let len = traps.map_or(0, <[u8]>::len);
        if len > MAX_BYTES - CHECKSUM - 4 || bytes.len() > MAX_BYTES - CHECKSUM - 4 - len {
            return Err(LoadError::export("debug file exceeds 16 MiB"));
        }
        bytes.extend_from_slice(&(len as u32).to_le_bytes());
        if let Some(data) = traps {
            validate_table(data)?;
            bytes.extend_from_slice(data);
            Ok(without_custom_section(module, TRAP_SECTION))
        } else {
            Ok(module.to_vec())
        }
    })?;
    bytes[MAGIC.len()..HEADER].copy_from_slice(&Sha256::digest(&stripped));
    let checksum = Sha256::digest(&bytes);
    bytes.extend_from_slice(&checksum);
    Ok((stripped, bytes))
}

pub(super) fn restore(wasm: &[u8], sidecar: &[u8]) -> LoadResult<Vec<u8>> {
    if !(HEADER + CHECKSUM..=MAX_BYTES).contains(&sidecar.len()) || !sidecar.starts_with(MAGIC) {
        return Err(invalid());
    }
    let (body, checksum) = sidecar.split_at(sidecar.len() - CHECKSUM);
    if &Sha256::digest(body)[..] != checksum {
        return Err(LoadError::export("debug file checksum mismatch"));
    }
    if body[MAGIC.len()..HEADER] != Sha256::digest(wasm)[..] {
        return Err(LoadError::export("debug file does not match stripped Wasm"));
    }
    let mut records = &body[HEADER..];
    let restored = rewrite(wasm, 0, &mut |module, traps| {
        if traps.is_some() {
            return Err(LoadError::export("debug file requires stripped Wasm"));
        }
        let (size, tail) = records.split_at_checked(4).ok_or_else(invalid)?;
        let len = u32::from_le_bytes(size.try_into().unwrap()) as usize;
        let (data, tail) = tail.split_at_checked(len).ok_or_else(invalid)?;
        records = tail;
        if data.is_empty() {
            return Ok(module.to_vec());
        }
        validate_table(data)?;
        Ok(with_custom_section(module, TRAP_SECTION, data))
    })?;
    if !records.is_empty() {
        return Err(invalid());
    }
    Ok(restored)
}

/// Check the exact artifact digest, framing, checksum and all location records.
pub fn verify(wasm: &[u8], sidecar: &[u8]) -> LoadResult<()> {
    restore(wasm, sidecar).map(drop)
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_runtime::{with_trap_table, SourceLocation};

    const CORE: &[u8] = b"\0asm\x01\0\0\0";
    const COMPONENT: &[u8] = b"\0asm\x0d\0\x01\0";

    fn table(width: u32) -> TrapTable {
        TrapTable {
            locations: vec![SourceLocation {
                file: "main.mb".into(),
                line: 3,
                column: 2,
                width,
                text: "éx".into(),
            }],
        }
    }

    #[test]
    fn only_root_locations_are_removed_from_bundled_core() {
        let dep = with_trap_table(CORE, &table(1));
        let base =
            with_custom_section(CORE, memobits_package_abi::BUNDLED_DEPENDENCY_SECTION, &dep);
        let wasm = with_trap_table(&base, &table(1));
        let (stripped, bytes) = split(&wasm).unwrap();
        assert_eq!(stripped, base);
        assert_eq!(restore(&stripped, &bytes).unwrap(), wasm);
        assert!(split(&with_trap_table(&wasm, &table(1))).is_err());
    }

    #[test]
    fn nested_components_preserve_unaffected_sections_and_module_order() {
        fn wrap(core: &[u8]) -> Vec<u8> {
            let mut child = COMPONENT.to_vec();
            // A non-minimal but valid size encoding for the unaffected module.
            child.extend_from_slice(&[1, 0x88, 0]);
            child.extend_from_slice(CORE);
            assert!(child.len() + 2 + core.len() < 128);
            child.extend_from_slice(&[1, core.len() as u8]);
            child.extend_from_slice(core);
            let mut outer = COMPONENT.to_vec();
            outer.extend_from_slice(&[4, child.len() as u8]);
            outer.extend_from_slice(&child);
            with_custom_section(&outer, "other", b"unchanged")
        }
        let wasm = wrap(&with_trap_table(CORE, &table(1)));
        let (stripped, bytes) = split(&wasm).unwrap();
        assert_eq!(stripped, wrap(CORE));
        assert_eq!(restore(&stripped, &bytes).unwrap(), wasm);
        assert!(split(&wasm[..20]).is_err());
    }

    #[test]
    fn even_empty_debug_files_require_the_exact_pair_and_checksum() {
        let (_, mut bytes) = split(CORE).unwrap();
        verify(CORE, &bytes).unwrap();
        assert!(verify(&with_custom_section(CORE, "x", b""), &bytes).is_err());
        assert!(verify(CORE, &bytes[1..]).is_err());
        bytes[HEADER] ^= 1;
        assert!(verify(CORE, &bytes).is_err());
    }

    #[test]
    fn valid_checksum_does_not_authorize_arbitrary_payloads_or_huge_carets() {
        for data in [
            CORE.to_vec(),
            table(u32::MAX).encode(),
            [table(1).encode(), b"bad\n".to_vec()].concat(),
        ] {
            let mut bytes = split(CORE).unwrap().1;
            bytes.truncate(HEADER);
            bytes.extend_from_slice(&(data.len() as u32).to_le_bytes());
            bytes.extend_from_slice(&data);
            let checksum = Sha256::digest(&bytes);
            bytes.extend_from_slice(&checksum);
            assert!(verify(CORE, &bytes).is_err());
        }
    }

    #[test]
    fn bounded_file_loading_restores_only_in_memory() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("guest.wasm");
        let debug = dir.path().join("guest.debug");
        let wasm = with_trap_table(CORE, &table(1));
        let (stripped, bytes) = split(&wasm).unwrap();
        fs::write(&path, &stripped).unwrap();
        fs::write(&debug, bytes).unwrap();
        assert_eq!(
            crate::load_with_debug(&path, false, Some(&debug))
                .unwrap()
                .0,
            wasm
        );
        assert_eq!(fs::read(path).unwrap(), stripped);
        fs::File::create(&debug)
            .unwrap()
            .set_len(MAX_BYTES as u64 + 1)
            .unwrap();
        assert!(read(&debug).is_err());
        assert!(read(dir.path()).is_err());
    }
}
