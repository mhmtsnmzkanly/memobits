//! Local file URI conversion for the LSP transport.
use std::{
    io,
    path::{Path, PathBuf},
};

pub(super) fn canonical_file(path: &Path) -> io::Result<PathBuf> {
    let mut ancestor = path;
    loop {
        match ancestor.canonicalize() {
            Ok(real) => {
                let suffix = path.strip_prefix(ancestor).expect("ancestor");
                let mut result = real;
                for component in suffix.components() {
                    match component {
                        std::path::Component::ParentDir => {
                            result.pop();
                        }
                        std::path::Component::Normal(part) => result.push(part),
                        _ => {}
                    }
                }
                return Ok(result.canonicalize().unwrap_or(result));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                ancestor = ancestor.parent().ok_or(e)?;
            }
            Err(e) => return Err(e),
        }
    }
}

/// Canonicalize the existing parent as well as existing files so an unsaved
/// document and its on-disk workspace use the same path spelling.
pub(crate) fn path_to_uri(path: &Path) -> io::Result<String> {
    let path = canonical_file(path)?;
    let text = path
        .to_str()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "file path is not UTF-8"))?;
    #[cfg(windows)]
    let text = {
        // canonicalize uses extended-length Windows paths. File URIs use
        // forward slashes, a leading slash for drive letters and an authority
        // for UNC shares, not the Windows verbatim path prefix.
        let path = if let Some(rest) = text.strip_prefix(r"\\?\UNC\") {
            format!("//{rest}")
        } else {
            text.strip_prefix(r"\\?\").unwrap_or(text).to_owned()
        };
        let path = path.replace('\\', "/");
        if let Some(rest) = path.strip_prefix("//") {
            rest.to_owned()
        } else {
            format!("/{path}")
        }
    };
    let mut uri = String::from("file://");
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || b"/:._~-".contains(&byte) {
            uri.push(byte as char);
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
    Ok(uri)
}

pub(crate) fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let (scheme, rest) = uri.split_once(':')?;
    if !scheme.eq_ignore_ascii_case("file") || !rest.starts_with('/') || rest.contains(['?', '#']) {
        return None;
    }
    let encoded = rest.strip_prefix("//").unwrap_or(rest);
    let bytes = encoded.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'%' {
            let high = *bytes.get(index + 1)?;
            let low = *bytes.get(index + 2)?;
            decoded.push((hex(high)? << 4) | hex(low)?);
            index += 3;
        } else {
            decoded.push(bytes[index]);
            index += 1;
        }
    }
    let decoded = String::from_utf8(decoded).ok()?;
    if decoded.contains('\0') {
        return None;
    }
    let decoded = if decoded
        .get(..10)
        .is_some_and(|part| part.eq_ignore_ascii_case("localhost/"))
    {
        decoded[9..].to_owned()
    } else {
        decoded
    };
    #[cfg(windows)]
    {
        let path = if let Some(rest) = decoded.strip_prefix('/') {
            // A local Windows file URI is file:///C:/path.
            if rest.as_bytes().get(1) != Some(&b':') {
                return None;
            }
            rest.to_owned()
        } else {
            // A UNC file URI is file://server/share/path.
            if !decoded.contains('/') {
                return None;
            }
            format!("//{decoded}")
        };
        Some(PathBuf::from(path.replace('/', "\\")))
    }
    #[cfg(not(windows))]
    {
        decoded.starts_with('/').then(|| PathBuf::from(decoded))
    }
}

fn hex(value: u8) -> Option<u8> {
    match value {
        b'0'..=b'9' => Some(value - b'0'),
        b'a'..=b'f' => Some(value - b'a' + 10),
        b'A'..=b'F' => Some(value - b'A' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn file_uri_round_trips_unsaved_paths() {
        let root = std::env::temp_dir().canonicalize().unwrap();
        let path = root.join("memobits URI # % \u{e7}.mb");
        let uri = path_to_uri(&path).unwrap();
        assert!(uri.starts_with("file:///") || cfg!(windows));
        assert!(uri.ends_with("memobits%20URI%20%23%20%25%20%C3%A7.mb"));
        let decoded = uri_to_path(&uri).unwrap();
        if uri.starts_with("file:///") {
            let alternate = uri.replacen("file:///", "FILE://LoCaLhOsT/", 1);
            assert_eq!(uri_to_path(&alternate).unwrap(), decoded);
        }
        assert_eq!(
            canonical_file(&root.join("missing/lower/../../virtual.mb")).unwrap(),
            root.join("virtual.mb")
        );
        assert_eq!(decoded.parent().unwrap().canonicalize().unwrap(), root);
        assert_eq!(decoded.file_name(), path.file_name());
        assert!(uri_to_path("https://example.com/file.mb").is_none());
        assert!(uri_to_path("file:///invalid%ZZ").is_none());
    }

    #[test]
    #[cfg(windows)]
    fn windows_file_uri_uses_drive_or_unc_paths() {
        assert_eq!(
            uri_to_path("file:///C:/Users/Test%20User/main.mb"),
            Some(PathBuf::from(r"C:\Users\Test User\main.mb"))
        );
        assert_eq!(
            uri_to_path("file://server/share/main.mb"),
            Some(PathBuf::from(r"\\server\share\main.mb"))
        );
    }
}
