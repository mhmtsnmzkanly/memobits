//! Bounded Core application result layouts. Offsets are relative to the parent.
use crate::{Scalar, VERSION};
use serde::{Deserialize, Serialize};

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Layout {
    pub size: u32,
    pub kind: Kind,
}

#[derive(Debug, Serialize, Deserialize)]
pub enum Kind {
    Leaf(u8),
    List(Box<Layout>),
    Array(u32, Box<Layout>),
    Record(Vec<(String, u32, Layout)>),
    Tuple(Vec<(String, u32, Layout)>),
    Enum(u32, Vec<(String, Option<(u32, Layout)>)>),
}

impl Layout {
    const PREFIX: [u8; 2] = [VERSION, 6];
    pub fn encode(&self) -> Option<Vec<u8>> {
        if !self.valid(0) {
            return None;
        }
        let mut bytes = Self::PREFIX.to_vec();
        serde_json::to_writer(&mut bytes, self).ok()?;
        (bytes.len() <= 65536).then_some(bytes)
    }
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() > 65536 {
            return None;
        }
        let layout: Self = serde_json::from_slice(bytes.strip_prefix(&Self::PREFIX)?).ok()?;
        layout.valid(0).then_some(layout)
    }
    fn valid(&self, depth: u8) -> bool {
        if depth > 24 || self.size == 0 {
            return false;
        }
        let fits = |offset: u32, child: &Layout| {
            offset
                .checked_add(child.size)
                .is_some_and(|end| end <= self.size)
                && child.valid(depth + 1)
        };
        match &self.kind {
            Kind::Leaf(tag) => Scalar::from_tag(*tag)
                .is_some_and(|s| *tag <= Scalar::String as u8 && s.width() == self.size),
            Kind::List(child) => self.size == 12 && child.valid(depth + 1),
            Kind::Array(n, child) => {
                n.checked_mul(child.size) == Some(self.size) && child.valid(depth + 1)
            }
            Kind::Record(fields) | Kind::Tuple(fields) => {
                let mut end = 0;
                !fields.is_empty()
                    && fields.iter().all(|(_, offset, child)| {
                        if *offset < end || !fits(*offset, child) {
                            return false;
                        }
                        end = offset + child.size;
                        true
                    })
            }
            Kind::Enum(width, cases) => {
                matches!(width, 1 | 2 | 4)
                    && *width <= self.size
                    && !cases.is_empty()
                    && cases.iter().all(|(_, payload)| {
                        payload
                            .as_ref()
                            .is_none_or(|(offset, child)| *offset >= *width && fits(*offset, child))
                    })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_truncated_overlapping_and_overflowing_layouts() {
        let leaf = || Layout {
            size: 4,
            kind: Kind::Leaf(Scalar::I32 as u8),
        };
        let valid = Layout {
            size: 8,
            kind: Kind::Array(2, Box::new(leaf())),
        };
        let bytes = valid.encode().unwrap();
        assert!(Layout::decode(&bytes).is_some());
        assert!(Layout::decode(&bytes[..bytes.len() - 1]).is_none());
        assert!(Layout {
            size: 8,
            kind: Kind::Record(vec![("a".into(), 0, leaf()), ("b".into(), 2, leaf())])
        }
        .encode()
        .is_none());
        assert!(Layout {
            size: 4,
            kind: Kind::Array(u32::MAX, Box::new(leaf()))
        }
        .encode()
        .is_none());
    }
}
