use crate::{Scalar, ERROR_ID_BYTES, MAX_NAME_BYTES};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VariantLayout {
    pub payload: Option<Scalar>,
    pub payload_offset: u32,
    pub size: u32,
    pub align: u32,
    pub canonical_payload_offset: u32,
    pub canonical_size: u32,
    pub canonical_align: u32,
}

pub(crate) fn align_up(value: u32, align: u32) -> Option<u32> {
    value
        .checked_add(align.checked_sub(1)?)?
        .checked_div(align)?
        .checked_mul(align)
}

pub(crate) fn valid_case_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErrorField<'a> {
    pub name: &'a str,
    pub scalar: Scalar,
    pub source_offset: u32,
    pub canonical_offset: u32,
    pub enum_cases: Option<&'a str>,
}

impl ErrorField<'_> {
    pub fn source_width(self) -> u32 {
        self.enum_cases
            .and_then(|cases| self.scalar.variant_layout(cases))
            .map_or_else(|| self.scalar.width(), |layout| layout.size)
    }

    pub fn source_align(self) -> u32 {
        self.enum_cases
            .and_then(|cases| self.scalar.variant_layout(cases))
            .map_or_else(|| self.scalar.align(), |layout| layout.align)
    }

    pub fn canonical_width(self) -> u32 {
        self.enum_cases
            .and_then(|cases| self.scalar.variant_layout(cases))
            .map_or_else(
                || self.scalar.canonical_width(),
                |layout| layout.canonical_size,
            )
    }

    pub fn canonical_align(self) -> u32 {
        self.enum_cases
            .and_then(|cases| self.scalar.variant_layout(cases))
            .map_or_else(|| self.scalar.align(), |layout| layout.canonical_align)
    }
}

pub fn parse_error_fields(fields: &str) -> Option<Vec<ErrorField<'_>>> {
    if fields.is_empty() {
        return Some(Vec::new());
    }
    fields
        .split(';')
        .map(|field| {
            let parts = field.split(',').collect::<Vec<_>>();
            let (name, scalar, source_offset, canonical_offset, enum_cases) = match parts.as_slice()
            {
                [name, scalar, source_offset, canonical_offset] => {
                    (*name, *scalar, *source_offset, *canonical_offset, None)
                }
                [name, scalar, source_offset, canonical_offset, cases] => (
                    *name,
                    *scalar,
                    *source_offset,
                    *canonical_offset,
                    Some(*cases),
                ),
                _ => return None,
            };
            let scalar = Scalar::from_tag(scalar.parse().ok()?)?;
            if (scalar.is_unit_enum() || scalar.is_payload_enum()) != enum_cases.is_some()
                || enum_cases.is_some_and(|cases| {
                    if scalar.is_unit_enum() {
                        !scalar.enum_cases_match_width(cases) || !valid_case_list(cases)
                    } else {
                        scalar.variant_layout(cases).is_none()
                    }
                })
            {
                return None;
            }
            Some(ErrorField {
                name,
                scalar,
                source_offset: source_offset.parse().ok()?,
                canonical_offset: canonical_offset.parse().ok()?,
                enum_cases,
            })
        })
        .collect()
}

pub(crate) fn valid_error_fields(
    fields: &str,
    result_size: u32,
    allow_nested_paths: bool,
    allow_lists: bool,
    allow_string_lists: bool,
    allow_recursive_lists: bool,
    allow_unit_enums: bool,
    allow_payload_enums: bool,
) -> bool {
    if fields.is_empty() {
        return true;
    }
    if fields.len() > MAX_NAME_BYTES {
        return false;
    }
    let mut names: std::collections::HashSet<&str> = std::collections::HashSet::new();
    let mut saw_code = false;
    let mut previous_source_end = ERROR_ID_BYTES;
    let mut previous_canonical_end = 0;
    let canonical_limit = result_size.saturating_sub(ERROR_ID_BYTES);
    for field in fields.split(';') {
        let parts = field.split(',').collect::<Vec<_>>();
        let (name, scalar, source, canonical, enum_cases) = match parts.as_slice() {
            [name, scalar, source, canonical] => (*name, *scalar, *source, *canonical, None),
            [name, scalar, source, canonical, cases] => {
                (*name, *scalar, *source, *canonical, Some(*cases))
            }
            _ => return false,
        };
        let Some(scalar) = scalar.parse::<u8>().ok().and_then(Scalar::from_tag) else {
            return false;
        };
        if (scalar.is_unit_enum() || scalar.is_payload_enum()) != enum_cases.is_some()
            || enum_cases.is_some_and(|cases| {
                if scalar.is_unit_enum() {
                    !scalar.enum_cases_match_width(cases) || !valid_case_list(cases)
                } else {
                    scalar.variant_layout(cases).is_none()
                }
            })
            || (scalar.is_unit_enum() && !allow_unit_enums)
            || (scalar.is_payload_enum() && !allow_payload_enums)
        {
            return false;
        }
        if scalar.list_element().is_some() && !allow_lists {
            return false;
        }
        if scalar.list_leaf() == Some(Scalar::String) && !allow_string_lists {
            return false;
        }
        if scalar.list_depth() > 1 && !allow_recursive_lists {
            return false;
        }
        let (Ok(source), Ok(canonical)) = (source.parse::<u32>(), canonical.parse::<u32>()) else {
            return false;
        };
        let variant_layout = enum_cases.and_then(|cases| scalar.variant_layout(cases));
        let width = variant_layout.map_or_else(|| scalar.width(), |layout| layout.size);
        let canonical_width =
            variant_layout.map_or_else(|| scalar.canonical_width(), |layout| layout.canonical_size);
        let align = variant_layout.map_or_else(|| scalar.align(), |layout| layout.align);
        let canonical_align =
            variant_layout.map_or_else(|| scalar.align(), |layout| layout.canonical_align);
        if name.is_empty()
            || (!allow_nested_paths && name.contains('.'))
            || name.split('.').any(|part| {
                part.is_empty()
                    || part
                        .bytes()
                        .any(|byte| !(byte.is_ascii_alphanumeric() || byte == b'_'))
            })
            || width == 0
            || !source.is_multiple_of(align)
            || !canonical.is_multiple_of(canonical_align)
            || source
                .checked_add(width)
                .is_none_or(|end| end > result_size)
            || source < previous_source_end
            || canonical < previous_canonical_end
            || canonical
                .checked_add(canonical_width)
                .is_none_or(|end| end > canonical_limit)
            || !names.insert(name)
        {
            return false;
        }
        if names.len() == 1 && name != "code" {
            return false;
        }
        if name == "code" {
            if scalar != Scalar::U32 || source != ERROR_ID_BYTES || canonical != 0 {
                return false;
            }
            saw_code = true;
        }
        previous_source_end = source + width;
        previous_canonical_end = canonical + canonical_width;
    }
    saw_code
}

pub(crate) fn valid_case_list(cases: &str) -> bool {
    let mut names = std::collections::HashSet::new();
    !cases.is_empty()
        && cases
            .split('|')
            .all(|case| valid_case_name(case) && names.insert(case))
}
