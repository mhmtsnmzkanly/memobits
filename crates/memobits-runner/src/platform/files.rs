//! Directory capabilities expose only single, validated child names.
use super::{id, Event, LIMIT};
use cap_std::{
    ambient_authority,
    fs::{Dir, OpenOptions},
};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs::File,
    io::{Read, Seek, SeekFrom, Write},
};

struct Directory {
    dir: Dir,
    read: bool,
    write: bool,
    delete: bool,
}
struct Handle {
    file: File,
    read: bool,
    write: bool,
    locked: bool,
}
pub(super) struct Files {
    dirs: BTreeMap<i32, Directory>,
    handles: BTreeMap<i32, Handle>,
    transferred: usize,
}
fn name(data: &[u8]) -> Result<&str, i32> {
    let n = std::str::from_utf8(data).map_err(|_| 2)?;
    if n.is_empty()
        || n.len() > 128
        || n == "."
        || n == ".."
        || !n
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
    {
        return Err(2);
    }
    Ok(n)
}
impl Files {
    pub(super) fn new(policy: &Value) -> Result<Self, String> {
        #[cfg(not(unix))]
        if policy["dirs"]
            .as_object()
            .is_some_and(|dirs| !dirs.is_empty())
        {
            return Err("directory grants require atomic no-follow support on Unix".into());
        }
        let mut out = Self {
            dirs: BTreeMap::new(),
            handles: BTreeMap::new(),
            transferred: 0,
        };
        if let Some(dirs) = policy["dirs"].as_object() {
            if dirs.len() > 64 {
                return Err("too many directory grants".into());
            }
            for (key, v) in dirs {
                let id = key
                    .parse::<i32>()
                    .ok()
                    .filter(|i| *i > 0 && i.to_string() == *key)
                    .ok_or("invalid directory ID")?;
                let path = v["path"].as_str().ok_or("directory path required")?;
                let dir =
                    Dir::open_ambient_dir(path, ambient_authority()).map_err(|e| e.to_string())?;
                out.dirs.insert(
                    id,
                    Directory {
                        dir,
                        read: v["read"] == true,
                        write: v["write"] == true,
                        delete: v["delete"] == true,
                    },
                );
            }
        }
        Ok(out)
    }
    fn dir(&self, id: i32) -> Result<&Directory, i32> {
        self.dirs.get(&id).ok_or(1)
    }
    fn handle(&mut self, id: i32) -> Result<&mut Handle, i32> {
        self.handles.get_mut(&id).ok_or(2)
    }
    fn vacant(&self, id: i32) -> Result<(), i32> {
        super::id(id)?;
        if self.handles.contains_key(&id) {
            return Err(2);
        }
        if self.handles.len() >= 16 {
            return Err(4);
        }
        Ok(())
    }
    pub(super) fn dispatch(
        &mut self,
        op: i32,
        a: [i32; 6],
        data: Vec<u8>,
        _binary: bool,
    ) -> Result<Option<Event>, i32> {
        let [req, dir, mode, _, _, _] = a;
        id(req)?;
        let mut ev = Event::result(req, 0);
        match op {
            1000 => {
                let d = self.dir(dir)?;
                if !d.read {
                    return Err(1);
                }
                let mut names = Vec::new();
                for entry in d.dir.entries().map_err(|_| 3)? {
                    let entry = entry.map_err(|_| 3)?;
                    let n = entry.file_name().into_string().map_err(|_| 3)?;
                    if name(n.as_bytes()).is_ok() {
                        names.push(n);
                    }
                    if names.len() > 4096 {
                        return Err(4);
                    }
                }
                names.sort();
                ev.data = serde_json::to_vec(&names).map_err(|_| 3)?;
                ev.x = names.len() as i32;
            }
            1001 | 1009 => {
                let d = self.dir(dir)?;
                if !d.write {
                    return Err(1);
                }
                let n = name(&data)?;
                if op == 1009 {
                    d.dir.create_dir(n).map_err(|_| 3)?;
                } else {
                    d.dir
                        .open_with(n, OpenOptions::new().write(true).create_new(true))
                        .map_err(|_| 3)?;
                }
            }
            1002 | 1010 => {
                let d = self.dir(dir)?;
                if !d.delete {
                    return Err(1);
                }
                let n = name(&data)?;
                if op == 1010 {
                    d.dir.remove_dir(n).map_err(|_| 3)?;
                } else {
                    d.dir.remove_file(n).map_err(|_| 3)?;
                }
            }
            1003 => {
                let d = self.dir(dir)?;
                if !d.read {
                    return Err(1);
                }
                let m = d.dir.symlink_metadata(name(&data)?).map_err(|_| 3)?;
                ev.x = i32::try_from(m.len()).map_err(|_| 4)?;
                ev.y = if m.is_file() {
                    1
                } else if m.is_dir() {
                    2
                } else {
                    0
                };
            }
            1004 => {
                self.vacant(req)?;
                let d = self.dir(dir)?;
                if !matches!(mode, 0..=2) {
                    return Err(2);
                }
                if (mode == 0 && !d.read) || (mode != 0 && !d.write) {
                    return Err(1);
                }
                let n = name(&data)?;
                let mut options = OpenOptions::new();
                if mode != 1 {
                    let m = d.dir.symlink_metadata(n).map_err(|_| 3)?;
                    if !m.is_file() || m.is_symlink() {
                        return Err(1);
                    }
                }
                #[cfg(unix)]
                {
                    use cap_std::fs::OpenOptionsExt;
                    options.custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW);
                }
                match mode {
                    0 => {
                        options.read(true);
                    }
                    1 => {
                        options.write(true).create_new(true);
                    }
                    2 => {
                        options.append(true);
                    }
                    _ => unreachable!(),
                }
                let file = d.dir.open_with(n, &options).map_err(|_| 3)?.into_std();
                if !file.metadata().map_err(|_| 3)?.is_file() {
                    return Err(1);
                }
                self.handles.insert(
                    req,
                    Handle {
                        file,
                        read: mode == 0,
                        write: mode != 0,
                        locked: false,
                    },
                );
            }
            1005 => {
                let count = usize::try_from(mode)
                    .ok()
                    .filter(|n| *n <= 65536)
                    .ok_or(2)?;
                if count > 1024 * LIMIT - self.transferred {
                    return Err(4);
                }
                let h = self.handle(dir)?;
                if !h.read {
                    return Err(1);
                }
                let mut buf = vec![0; count];
                let n = h.file.read(&mut buf).map_err(|_| 3)?;
                buf.truncate(n);
                self.transferred = self
                    .transferred
                    .checked_add(n)
                    .filter(|n| *n <= 1024 * LIMIT)
                    .ok_or(4)?;
                ev.data = buf;
                ev.binary = true;
                ev.x = n as i32;
            }
            1006 => {
                if data.len() > 65536 || self.transferred.saturating_add(data.len()) > 1024 * LIMIT
                {
                    return Err(4);
                }
                let h = self.handle(dir)?;
                if !h.write {
                    return Err(1);
                }
                h.file.write_all(&data).map_err(|_| 3)?;
                self.transferred += data.len();
                ev.x = data.len() as i32;
            }
            1007 => {
                let offset = u64::try_from(mode).map_err(|_| 2)?;
                self.handle(dir)?
                    .file
                    .seek(SeekFrom::Start(offset))
                    .map_err(|_| 3)?;
            }
            1008 => {
                self.handles.remove(&req).ok_or(2)?;
                return Ok(None);
            }
            _ => return Err(1),
        }
        Ok(Some(ev))
    }
    pub(super) fn system(&mut self, op: i32, a: [i32; 6]) -> Result<Option<Event>, i32> {
        let [req, _, _, _, _, _] = a;
        id(req)?;
        let mut ev = Event::result(req, 0);
        match op {
            1400 => {
                ev.data=serde_json::to_vec(&serde_json::json!({"os":std::env::consts::OS,"arch":std::env::consts::ARCH,"parallelism":std::thread::available_parallelism().map_or(1,usize::from)})).map_err(|_|3)?;
            }
            1401 => {
                self.vacant(req)?;
                let file = tempfile::tempfile().map_err(|_| 3)?;
                self.handles.insert(
                    req,
                    Handle {
                        file,
                        read: true,
                        write: true,
                        locked: false,
                    },
                );
            }
            1402 => {
                let h = self.handle(a[1])?;
                if h.locked {
                    return Err(2);
                }
                fs2::FileExt::try_lock_exclusive(&h.file).map_err(|_| 3)?;
                h.locked = true;
            }
            1403 => {
                let h = self.handle(req)?;
                if !h.locked {
                    return Err(2);
                }
                fs2::FileExt::unlock(&h.file).map_err(|_| 3)?;
                h.locked = false;
                return Ok(None);
            }
            _ => return Err(1),
        }
        Ok(Some(ev))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[cfg(unix)]
    #[test]
    fn scoped_files_binary_seek_append_and_cleanup() {
        let tmp = tempfile::tempdir().unwrap();
        let p = json!({"dirs":{"1":{"path":tmp.path(),"read":true,"write":true,"delete":true},
                             "2":{"path":tmp.path(),"read":true}}});
        let mut files = Files::new(&p).unwrap();
        let mut call = |op, a, data: &[u8]| files.dispatch(op, a, data.to_vec(), true);
        assert_eq!(call(1001, [1, 2, 0, 0, 0, 0], b"x").unwrap_err(), 1);
        assert_eq!(call(1001, [1, 1, 0, 0, 0, 0], b"../escape").unwrap_err(), 2);
        call(1004, [2, 1, 1, 0, 0, 0], b"data").unwrap();
        call(1006, [3, 2, 0, 0, 0, 0], &[0, 255, 42]).unwrap();
        call(1008, [2, 0, 0, 0, 0, 0], b"").unwrap();
        call(1004, [4, 1, 2, 0, 0, 0], b"data").unwrap();
        call(1006, [5, 4, 0, 0, 0, 0], &[7]).unwrap();
        call(1008, [4, 0, 0, 0, 0, 0], b"").unwrap();
        call(1004, [6, 1, 0, 0, 0, 0], b"data").unwrap();
        call(1007, [7, 6, 1, 0, 0, 0], b"").unwrap();
        let ev = call(1005, [8, 6, 3, 0, 0, 0], b"").unwrap().unwrap();
        assert_eq!(ev.data, [255, 42, 7]);
        call(1008, [6, 0, 0, 0, 0, 0], b"").unwrap();
        assert_eq!(call(1005, [9, 6, 1, 0, 0, 0], b"").unwrap_err(), 2);
        assert_eq!(
            call(1003, [10, 1, 0, 0, 0, 0], b"data").unwrap().unwrap().x,
            4
        );
        call(1002, [11, 1, 0, 0, 0, 0], b"data").unwrap();
        assert!(!tmp.path().join("data").exists());
    }

    #[cfg(unix)]
    #[test]
    fn reject_symlinks_and_special_files() {
        let tmp = tempfile::tempdir().unwrap();
        let outside = tempfile::NamedTempFile::new().unwrap();
        std::os::unix::fs::symlink(outside.path(), tmp.path().join("link")).unwrap();
        let mut files =
            Files::new(&json!({"dirs":{"1":{"path":tmp.path(),"read":true,"write":true}}}))
                .unwrap();
        assert_eq!(
            files
                .dispatch(1004, [1, 1, 0, 0, 0, 0], b"link".to_vec(), false)
                .unwrap_err(),
            1
        );
        assert_eq!(
            files
                .dispatch(1004, [1, 1, 2, 0, 0, 0], b"link".to_vec(), false)
                .unwrap_err(),
            1
        );
    }

    #[test]
    fn temporary_file_locks_and_releases() {
        let mut files = Files::new(&json!({})).unwrap();
        files.system(1401, [1, 0, 0, 0, 0, 0]).unwrap();
        files.system(1402, [2, 1, 0, 0, 0, 0]).unwrap();
        assert_eq!(files.system(1402, [3, 1, 0, 0, 0, 0]).unwrap_err(), 2);
        files.system(1403, [1, 0, 0, 0, 0, 0]).unwrap();
        files
            .dispatch(1008, [1, 0, 0, 0, 0, 0], vec![], false)
            .unwrap();
    }
    #[test]
    fn rejected_read_does_not_advance_cursor() {
        let mut files = Files::new(&json!({})).unwrap();
        files.system(1401, [1, 0, 0, 0, 0, 0]).unwrap();
        let file = &mut files.handles.get_mut(&1).unwrap().file;
        file.write_all(b"abc").unwrap();
        file.seek(SeekFrom::Start(0)).unwrap();
        files.transferred = 1024 * LIMIT - 1;
        assert_eq!(
            files
                .dispatch(1005, [2, 1, 2, 0, 0, 0], vec![], true)
                .unwrap_err(),
            4
        );
        assert_eq!(
            files
                .handles
                .get_mut(&1)
                .unwrap()
                .file
                .stream_position()
                .unwrap(),
            0
        );
    }

    #[cfg(unix)]
    #[test]
    fn fifo_is_rejected_without_blocking() {
        let tmp = tempfile::tempdir().unwrap();
        let path =
            std::ffi::CString::new(tmp.path().join("fifo").as_os_str().as_encoded_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(path.as_ptr(), 0o600) }, 0);
        let mut files =
            Files::new(&json!({"dirs":{"1":{"path":tmp.path(),"read":true,"write":true}}}))
                .unwrap();
        let start = std::time::Instant::now();
        assert_eq!(
            files
                .dispatch(1004, [1, 1, 0, 0, 0, 0], b"fifo".to_vec(), false)
                .unwrap_err(),
            1
        );
        assert_eq!(
            files
                .dispatch(1004, [1, 1, 2, 0, 0, 0], b"fifo".to_vec(), false)
                .unwrap_err(),
            1
        );
        assert!(start.elapsed() < std::time::Duration::from_secs(1));
    }
}
