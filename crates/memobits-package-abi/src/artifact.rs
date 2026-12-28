//! The outer artifact describes execution policy. ABI-specific sections
//! retain their own versioning, including those inside a component.
use crate::{codec::append_custom_section, Error, PackageIdentity};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use wasmparser::{Parser, Payload};

pub const SECTION: &str = "memobits.artifact";
/// Version accepted by both the artifact header and its JSON locator.
pub const VERSION: u8 = 2;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Memory {
    Internal,
    Isolated,
}
pub const MAX_LOCATOR_BYTES: usize = 16 << 20;
const MAX_BYTES: usize = 1 << 20;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Kind {
    Application,
    Library,
    Tests,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Allocator {
    Growable,
    Fixed { pages: Option<u32> },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Dependency {
    pub package: PackageIdentity,
    pub sha256: [u8; 32],
    pub external: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Header {
    pub package: PackageIdentity,
    pub kind: Kind,
    pub host: String,
    pub entry: Option<String>,
    pub allocator: Allocator,
    pub stack_size: u32,
    pub required: Vec<String>,
    pub optional: Vec<String>,
    pub dependencies: Vec<Dependency>,
    pub dependency_memory: std::collections::BTreeMap<String, Memory>,
}

fn invalid(detail: &str) -> Error {
    Error::Invalid(format!("invalid {SECTION} header: {detail}"))
}

pub fn valid_identity_atom(s: &str) -> bool {
    !s.is_empty()
        && s != "."
        && s != ".."
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"._+-".contains(&b))
}

fn identifier(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn identity(p: &PackageIdentity) -> bool {
    valid_identity_atom(&p.name) && p.version.as_deref().is_none_or(valid_identity_atom)
}

fn ordered(names: &[String]) -> bool {
    names.iter().all(|name| valid_identity_atom(name))
        && names.windows(2).all(|pair| pair[0] < pair[1])
}

impl Dependency {
    /// Match the package linker order, including transitive dependencies.
    pub fn key(&self) -> String {
        match &self.package.version {
            Some(version) => format!("{}@{version}", self.package.name),
            None => self.package.name.clone(),
        }
    }
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Location {
    package: PackageIdentity,
    path: Option<String>,
    sha256: String,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Locator {
    format_version: u8,
    module: Location,
    dependencies: Vec<Location>,
    dependency_memory: std::collections::BTreeMap<String, Memory>,
}

fn hex(hash: &[u8; 32]) -> String {
    use std::fmt::Write;
    let mut text = String::with_capacity(64);
    for b in hash {
        write!(text, "{b:02x}").expect("writing into a string");
    }
    text
}

impl Header {
    // Derive expected paths from the artifact name. Never follow a path
    // supplied by an unverified locator.
    fn locator(&self, filename: &str, wasm: &[u8]) -> Result<Locator, Error> {
        if filename.is_empty()
            || filename.len() > 255
            || matches!(filename, "." | "..")
            || filename.contains(['/', '\\', ':'])
            || filename.chars().any(char::is_control)
        {
            return Err(invalid("expected a portable artifact filename"));
        }
        if Header::read(wasm)?.as_ref() != Some(self) {
            return Err(invalid("artifact and locator metadata differ"));
        }
        let mut index = 0;
        let dependencies = self
            .dependencies
            .iter()
            .map(|d| {
                let path = d.external.then(|| {
                    let p = format!("{filename}.dependencies/dependency-{index:04}.wasm");
                    index += 1;
                    p
                });
                Location {
                    package: d.package.clone(),
                    path,
                    sha256: hex(&d.sha256),
                }
            })
            .collect();
        Ok(Locator {
            format_version: VERSION,
            dependency_memory: self.dependency_memory.clone(),
            module: Location {
                package: self.package.clone(),
                path: Some(filename.to_owned()),
                sha256: hex(&digest(wasm)),
            },
            dependencies,
        })
    }

    pub fn locator_json(&self, filename: &str, wasm: &[u8]) -> Result<Vec<u8>, Error> {
        let bytes = serde_json::to_vec_pretty(&self.locator(filename, wasm)?)
            .map_err(|_| invalid("cannot serialize locator"))?;
        if bytes.len() > MAX_LOCATOR_BYTES {
            return Err(invalid("locator exceeds 16 MiB"));
        }
        Ok(bytes)
    }

    pub fn check_locator(&self, filename: &str, wasm: &[u8], json: &[u8]) -> Result<(), Error> {
        if json.len() > MAX_LOCATOR_BYTES {
            return Err(invalid("locator exceeds 16 MiB"));
        }
        let locator: Locator =
            serde_json::from_slice(json).map_err(|_| invalid("malformed locator"))?;
        if locator != self.locator(filename, wasm)? {
            return Err(invalid("locator identity, path or hash mismatch"));
        }
        Ok(())
    }

    fn validate(&self) -> Result<(), Error> {
        if !identity(&self.package) || !valid_identity_atom(&self.host) {
            return Err(invalid("invalid package or host"));
        }
        if matches!(self.kind, Kind::Application) != self.entry.is_some()
            || self
                .entry
                .as_deref()
                .is_some_and(|s| !s.split("::").all(identifier))
        {
            return Err(invalid("entry does not match artifact kind"));
        }
        if !(4096..=268435456).contains(&self.stack_size)
            || !self.stack_size.is_multiple_of(16)
            || matches!(self.allocator, Allocator::Fixed { pages: Some(n) } if !(1..=65534).contains(&n))
        {
            return Err(invalid("invalid memory settings"));
        }
        if !ordered(&self.required)
            || !ordered(&self.optional)
            || self
                .required
                .iter()
                .any(|name| self.optional.binary_search(name).is_ok())
        {
            return Err(invalid("capabilities must be sorted, unique and disjoint"));
        }
        if !self.dependency_memory.keys().all(|alias| identifier(alias))
            || !self.dependencies.iter().all(|d| identity(&d.package))
            || self
                .dependencies
                .windows(2)
                .any(|pair| pair[0].key() >= pair[1].key())
        {
            return Err(invalid("invalid or unordered dependency identities"));
        }
        Ok(())
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        self.validate()?;
        let mut bytes = vec![VERSION];
        bytes.extend(postcard::to_allocvec(self).map_err(|_| invalid("cannot encode payload"))?);
        if bytes.len() > MAX_BYTES {
            return Err(invalid("payload exceeds 1 MiB"));
        }
        Ok(bytes)
    }

    fn decode(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > MAX_BYTES || bytes.first() != Some(&VERSION) {
            return Err(invalid("unsupported version or excessive length"));
        }
        let header: Header =
            postcard::from_bytes(&bytes[1..]).map_err(|_| invalid("malformed payload"))?;
        // Reject trailing bytes and alternate integer encodings.
        if header.encode()? != bytes {
            return Err(invalid("noncanonical encoding"));
        }
        Ok(header)
    }

    /// Scan only the outer module or component. The caller validates the
    /// Wasm and checks actual imports against policy before execution.
    pub fn read(wasm: &[u8]) -> Result<Option<Self>, Error> {
        let mut depth = 0usize;
        let mut found = None;
        for item in Parser::new(0).parse_all(wasm) {
            match item.map_err(|e| Error::Invalid(e.to_string()))? {
                Payload::ModuleSection { .. } | Payload::ComponentSection { .. } => depth += 1,
                Payload::End(_) if depth > 0 => depth -= 1,
                Payload::CustomSection(section) if depth == 0 && section.name() == SECTION => {
                    if found.is_some() {
                        return Err(invalid("duplicate section"));
                    }
                    found = Some(Self::decode(section.data())?);
                }
                _ => {}
            }
        }
        Ok(found)
    }

    pub fn append(&self, wasm: &[u8]) -> Result<Vec<u8>, Error> {
        if Self::read(wasm)?.is_some() {
            return Err(invalid("duplicate section"));
        }
        Ok(append_custom_section(wasm, SECTION, &self.encode()?))
    }
}

pub fn digest(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasm_encoder::{Component, ComponentSectionId, Module, RawSection};

    fn fixture() -> Header {
        Header {
            package: PackageIdentity {
                name: "args".into(),
                version: Some("0.1.0".into()),
            },
            kind: Kind::Application,
            host: "cli".into(),
            entry: Some("main::main".into()),
            allocator: Allocator::Growable,
            stack_size: 10240,
            required: vec!["console".into()],
            optional: vec![],
            dependencies: vec![],
            dependency_memory: Default::default(),
        }
    }

    #[test]
    fn stable_v2_header_and_checked_dependencies() {
        assert!(Header::decode(b"\x01\x04args\x01\x050.1.0\x00\x03cli\x01\x0amain::main\x00\x80\x50\x01\x07console\x00\x00").is_err());
        let mut h = fixture();
        let bytes = h.encode().unwrap();
        assert_eq!(bytes, b"\x02\x04args\x01\x050.1.0\x00\x03cli\x01\x0amain::main\x00\x80\x50\x01\x07console\x00\x00\x00");
        let wasm = Module::new().finish();
        assert_eq!(Header::read(&wasm).unwrap(), None);
        h.dependencies.push(Dependency {
            package: PackageIdentity {
                name: "lib".into(),
                version: None,
            },
            sha256: digest(&wasm),
            external: true,
        });
        let built = h.append(&wasm).unwrap();
        assert_eq!(Header::read(&built).unwrap(), Some(h.clone()));
        assert_eq!(built, h.append(&wasm).unwrap());
        assert!(h.append(&built).is_err());
        assert!(Header::read(&append_custom_section(&built, SECTION, &bytes)).is_err());
        h.dependencies[0].package.name = "../lib".into();
        assert!(h.encode().is_err());
    }

    #[test]
    fn locator_binds_only_expected_files_and_carries_no_policy() {
        let mut h = fixture();
        for name in ["a", "b", "c"] {
            h.dependencies.push(Dependency {
                package: PackageIdentity {
                    name: name.into(),
                    version: None,
                },
                sha256: digest(name.as_bytes()),
                external: name != "b",
            });
        }
        let wasm = h.append(&Module::new().finish()).unwrap();
        let json = h.locator_json("demo.wasm", &wasm).unwrap();
        h.check_locator("demo.wasm", &wasm, &json).unwrap();
        let text = String::from_utf8(json.clone()).unwrap();
        assert!(!text.contains("console"));
        assert!(!text.contains("required"));
        assert!(text.contains("demo.wasm.dependencies/dependency-0001.wasm"));
        assert!(!text.contains("dependency-0002"));
        assert!(h
            .check_locator(
                "demo.wasm",
                &wasm,
                text.replace("demo.wasm", "../demo.wasm").as_bytes()
            )
            .is_err());
        assert!(h.locator_json("../demo.wasm", &wasm).is_err());
        assert!(h.locator_json(&"a".repeat(256), &wasm).is_err());
        assert!(h
            .check_locator("demo.wasm", &wasm, &vec![0; MAX_LOCATOR_BYTES + 1])
            .unwrap_err()
            .to_string()
            .contains("16 MiB"));
        let other = append_custom_section(&wasm, "extra", b"changed");
        assert!(h.check_locator("demo.wasm", &other, &json).is_err());
        h.dependencies[1].package.name = "a".into();
        assert!(h.encode().is_err());
    }

    #[test]
    fn nested_policy_cannot_supply_the_outer_header() {
        let mut inner = fixture();
        inner.kind = Kind::Library;
        inner.entry = None;
        let mut component = Component::new();
        component.section(&RawSection {
            id: ComponentSectionId::CoreModule.into(),
            data: &inner.append(&Module::new().finish()).unwrap(),
        });
        let bytes = component.finish();
        assert_eq!(Header::read(&bytes).unwrap(), None);
        let outer = fixture().append(&bytes).unwrap();
        wasmparser::Validator::new().validate_all(&outer).unwrap();
        assert_eq!(Header::read(&outer).unwrap(), Some(fixture()));
    }

    #[test]
    fn reject_truncated_noncanonical_and_unsupported_headers() {
        let bytes = fixture().encode().unwrap();
        for n in 0..bytes.len() {
            assert!(Header::decode(&bytes[..n]).is_err());
        }
        let mut bad = bytes.clone();
        bad[0] = VERSION + 1;
        assert!(Header::decode(&bad).is_err());
        let mut bad = bytes.clone();
        bad.push(0);
        assert!(Header::decode(&bad).is_err());
        let mut bad = bytes;
        bad.splice(1..2, [0x84, 0]);
        assert!(Header::decode(&bad).is_err());
        assert!(Header::decode(&vec![1; MAX_BYTES + 1]).is_err());
    }

    #[test]
    fn reject_inconsistent_policy_even_when_postcard_is_valid() {
        for change in [
            (|h: &mut Header| h.host = "https://host".into()) as fn(&mut Header),
            |h| h.entry = None,
            |h| h.entry = Some("1::a-b".into()),
            |h| h.entry = Some("foo.bar".into()),
            |h| h.entry = Some("main::+".into()),
            |h| h.kind = Kind::Library,
            |h| h.stack_size = 4097,
            |h| h.allocator = Allocator::Fixed { pages: Some(0) },
            |h| h.optional = h.required.clone(),
            |h| h.required.push("console".into()),
            |h| h.required.push("clock".into()),
        ] {
            let mut h = fixture();
            change(&mut h);
            let mut bytes = vec![VERSION];
            bytes.extend(postcard::to_allocvec(&h).unwrap());
            assert!(Header::decode(&bytes).is_err());
        }
    }
}
