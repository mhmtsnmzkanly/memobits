//! Explicit single-file grants. Guest bytes are never interpreted as OS paths.
use crate::inputs::{text, Access};
use std::{
    collections::BTreeMap,
    fs::File,
    io::{Read, Write},
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
};

pub const READ: &str = "memobits:fs_read";
pub const WRITE: &str = "memobits:fs_write";
pub const MAX_FILES: usize = 64;
pub const MAX_KEY: usize = 128;
pub const MAX_BYTES: usize = 1 << 20;
pub type Paths = BTreeMap<String, PathBuf>;
pub type Snapshot = Arc<BTreeMap<String, Arc<str>>>;

pub fn valid_key(key: &str) -> bool {
    (1..=MAX_KEY).contains(&key.len())
        && key.bytes().enumerate().all(|(i, c)| {
            c.is_ascii_alphanumeric() || c == b'_' || (i != 0 && matches!(c, b'-' | b'.'))
        })
}

struct Target {
    #[cfg(unix)]
    parent: File,
    #[cfg(unix)]
    leaf: std::ffi::OsString,
    #[cfg(not(unix))]
    path: PathBuf,
}

impl Target {
    fn new(path: &Path) -> std::io::Result<Self> {
        let leaf = path.file_name().ok_or(std::io::ErrorKind::InvalidInput)?;
        // file_name strips trailing separators and dot components.
        let raw = path.to_str().ok_or(std::io::ErrorKind::InvalidInput)?;
        if raw
            .rsplit(std::path::is_separator)
            .next()
            .is_none_or(|s| s.is_empty() || s == "." || s.contains('\0'))
        {
            return Err(std::io::ErrorKind::InvalidInput.into());
        }
        #[cfg(windows)]
        if leaf.to_string_lossy().contains(':') {
            return Err(std::io::ErrorKind::InvalidInput.into());
        }
        if !cfg!(any(unix, windows)) {
            return Err(std::io::ErrorKind::Unsupported.into());
        }
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        #[cfg(unix)]
        {
            use rustix::fs::{open, Mode, OFlags};
            let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC;
            Ok(Self {
                parent: open(parent, flags, Mode::empty())?.into(),
                leaf: leaf.to_owned(),
            })
        }
        #[cfg(not(unix))]
        {
            Ok(Self {
                path: parent.canonicalize()?.join(leaf),
            })
        }
    }

    #[cfg(unix)]
    fn open(&self, create: bool) -> std::io::Result<File> {
        use rustix::fs::{openat, Mode, OFlags};
        let common = OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK;
        let (flags, mode) = if create {
            (
                OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL,
                Mode::RUSR | Mode::WUSR,
            )
        } else {
            (OFlags::RDONLY, Mode::empty())
        };
        Ok(openat(&self.parent, &self.leaf, common | flags, mode)?.into())
    }
    #[cfg(not(unix))]
    fn open(&self, create: bool) -> std::io::Result<File> {
        let mut options = File::options();
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            options.custom_flags(0x00200000); // FILE_FLAG_OPEN_REPARSE_POINT
        }
        options
            .read(!create)
            .write(create)
            .create_new(create)
            .open(&self.path)
    }
}

fn validate(paths: &Paths) -> Result<(), &'static str> {
    if paths.len() > MAX_FILES || !paths.keys().all(|k| valid_key(k)) {
        return Err("invalid file grant name or too many files");
    }
    Ok(())
}

pub fn snapshot(paths: &Paths) -> Result<Snapshot, &'static str> {
    validate(paths)?;
    let mut remaining = MAX_BYTES;
    let mut files = BTreeMap::new();
    for (key, path) in paths {
        let file = Target::new(path)
            .and_then(|p| p.open(false))
            .map_err(|_| "cannot open granted input file")?;
        let meta = file.metadata().map_err(|_| "file metadata unavailable")?;
        #[cfg(windows)]
        {
            use std::os::windows::fs::MetadataExt;
            if meta.file_attributes() & 0x400 != 0 {
                return Err("file input cannot be a reparse point");
            }
        }
        if !meta.is_file() || meta.is_symlink() {
            return Err("file input must be a regular file");
        }
        let mut value = String::new();
        file.take(remaining as u64 + 1)
            .read_to_string(&mut value)
            .map_err(|_| "cannot read file as UTF-8")?;
        remaining = remaining
            .checked_sub(value.len())
            .ok_or("file input byte limit exceeded")?;
        files.insert(key.clone(), Arc::from(value));
    }
    Ok(Arc::new(files))
}

pub struct Outputs(Mutex<Quota>);
struct Quota {
    targets: BTreeMap<String, Target>,
    deletes: BTreeMap<String, Target>,
    moves: BTreeMap<String, Target>,
    remaining: usize,
}

impl Outputs {
    pub fn prepare(paths: &Paths) -> Result<Arc<Self>, &'static str> {
        Self::with_changes(paths, &Paths::new(), &Paths::new())
    }

    pub fn with_changes(
        paths: &Paths,
        deletes: &Paths,
        moves: &Paths,
    ) -> Result<Arc<Self>, &'static str> {
        fn bind(paths: &Paths) -> Result<BTreeMap<String, Target>, &'static str> {
            validate(paths)?;
            paths
                .iter()
                .map(|(name, path)| {
                    Ok((
                        name.clone(),
                        Target::new(path).map_err(|_| "invalid output file grant")?,
                    ))
                })
                .collect()
        }
        let targets = bind(paths)?;
        let deletes = bind(deletes)?;
        let moves = bind(moves)?;
        Ok(Arc::new(Self(Mutex::new(Quota {
            targets,
            deletes,
            moves,
            remaining: MAX_BYTES,
        }))))
    }
}

impl Target {
    fn regular(&self) -> bool {
        self.open(false)
            .and_then(|f| f.metadata())
            .is_ok_and(|m| m.is_file() && !m.is_symlink())
    }
    fn delete(&self) -> bool {
        if !self.regular() {
            return false;
        }
        #[cfg(unix)]
        {
            rustix::fs::unlinkat(&self.parent, &self.leaf, rustix::fs::AtFlags::empty()).is_ok()
        }
        #[cfg(not(unix))]
        {
            std::fs::remove_file(&self.path).is_ok()
        }
    }
    fn transfer(&self, dest: &Target) -> bool {
        if !self.regular() {
            return false;
        }
        #[cfg(any(target_os = "linux", target_os = "android", target_vendor = "apple"))]
        {
            rustix::fs::renameat_with(
                &self.parent,
                &self.leaf,
                &dest.parent,
                &dest.leaf,
                rustix::fs::RenameFlags::NOREPLACE,
            )
            .is_ok()
        }
        #[cfg(windows)]
        {
            // A hard link fails if the destination exists. Only unlink after success.
            std::fs::hard_link(&self.path, &dest.path).is_ok() && self.delete()
        }
        #[cfg(not(any(
            target_os = "linux",
            target_os = "android",
            target_vendor = "apple",
            windows
        )))]
        {
            let _ = dest;
            false
        }
    }
}

pub fn change(
    access: &Access<Arc<Outputs>>,
    op: &str,
    memory: &[u8],
    source: (i32, i32),
    destination: (i32, i32),
) -> Result<i32, &'static str> {
    let outputs = access.get()?;
    if source.1 as usize > MAX_KEY || destination.1 as usize > MAX_KEY {
        return Ok(0);
    }
    let source = text(memory, source.0, source.1)?;
    let dest = text(memory, destination.0, destination.1)?;
    let mut quota = outputs.0.lock().map_err(|_| "file output unavailable")?;
    let changed = match op {
        "delete" => quota
            .deletes
            .remove(source)
            .is_some_and(|target| target.delete()),
        "move" | "rename"
            if quota.moves.contains_key(source) && quota.targets.contains_key(dest) =>
        {
            let from = quota.moves.remove(source).unwrap();
            let to = quota.targets.remove(dest).unwrap();
            from.transfer(&to)
        }
        _ => false,
    };
    Ok(i32::from(changed))
}

pub fn create(
    access: &Access<Arc<Outputs>>,
    memory: &[u8],
    key: i32,
    size: i32,
    ptr: i32,
    len: i32,
) -> Result<i32, &'static str> {
    let outputs = access.get()?;
    if size as u32 as usize > MAX_KEY || len as u32 as usize > MAX_BYTES {
        return Ok(0);
    }
    let name = text(memory, key, size)?;
    let mut quota = outputs.0.lock().map_err(|_| "file output unavailable")?;
    if len as u32 as usize > quota.remaining || !quota.targets.contains_key(name) {
        return Ok(0);
    }
    let value = text(memory, ptr, len)?;
    // Each target permits one creation attempt, including failed writes.
    let target = quota
        .targets
        .remove(name)
        .ok_or("file output unavailable")?;
    let Ok(mut file) = target.open(true) else {
        return Ok(0);
    };
    quota.remaining -= value.len();
    drop(quota);
    Ok(i32::from(file.write_all(value.as_bytes()).is_ok()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    #[test]
    fn output_budget_and_single_use_targets_survive_clones() {
        let dir = std::env::temp_dir().join(format!("mb-outputs-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let paths = Paths::from([("a".into(), dir.join("a")), ("b".into(), dir.join("b"))]);
        let outputs = Access::Granted(Outputs::prepare(&paths).unwrap());
        let mut data = vec![b'a'; MAX_BYTES];
        data[1] = b'b';
        assert!(create(&Access::Denied, &data, 0, 1, 0, 1).is_err());
        assert_eq!(
            create(&outputs, &data, 0, 1, 0, MAX_BYTES as i32 + 1),
            Ok(0)
        );
        assert!(create(&outputs, &data, 0, 1, -1, 2).is_err());
        assert!(create(&outputs, b"a\xff", 0, 1, 1, 1).is_err());
        assert_eq!(create(&outputs, &data, 0, 1, 0, MAX_BYTES as i32), Ok(1));
        fs::remove_file(dir.join("a")).unwrap();
        assert_eq!(create(&outputs.clone(), &data, 0, 1, 0, 0), Ok(0));
        assert_eq!(create(&outputs.clone(), &data, 1, 1, 0, 1), Ok(0));
        assert_eq!(create(&outputs, &data, 1, 1, 0, 0), Ok(1));
        fs::remove_file(dir.join("b")).unwrap();
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn directory_forms_and_excessive_grants_are_rejected() {
        for path in ["name/", "name/.", "..", ""] {
            assert!(Target::new(Path::new(path)).is_err(), "{path}");
        }
        let paths = (0..=MAX_FILES)
            .map(|i| (i.to_string(), PathBuf::from("a")))
            .collect();
        assert!(Outputs::prepare(&paths).is_err());
        assert!(snapshot(&paths).is_err());
    }
}
