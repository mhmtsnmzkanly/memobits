//! Private wire format shared by the Wasm backend and runner.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

pub const SECTION: &str = "memobits.entry";
/// Versioned per-export outcome metadata for library artifacts.
pub const LIBRARY_SECTION: &str = "memobits.library.exports";
pub const ENTRY_EXPORT: &str = "main";
pub const MEMORY_EXPORT: &str = "__mb_entry_memory_v1";
pub const RESULT_ALIGNMENT: u32 = 16;
pub const ERROR_ID_BYTES: u32 = 4;
/// Version 2 replaced the three-state Attempt family with a `T ?! E` family and
/// added the optional payload offset. Version 3 adds one bounded nested-option
/// entry family while continuing to decode version 2 metadata. Version 4 adds
/// Unit result successes while preserving prior versions. Version 5 carries
/// a bounded primitive/String-field description for returned Error values. Version 6
/// extends scalar nested options to sixteen levels; the same offset encoding
/// now permits thirty-two. Version 7 allows dotted
/// field paths for nested Error records. Version 8 describes primitive Lists,
/// version 9 adds `List<String>`, version 10 adds recursive Lists in Error
/// fields, version 11 adds unit-enum Error fields, and version 12 adds primitive
/// payload-enum Error fields.
const VERSION: u8 = 12;
pub const MAX_NESTED_OPTION_DEPTH: u32 = 32;
const HEADER_BYTES: usize = 13;
const MAX_NAME_BYTES: usize = 4096;
const LIBRARY_VERSION: u8 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// `T ! E`: tag 0 is `Ok(T)`, tag 1 is `Err(E)`.
    Result,
    /// `T ?! E` (`Result<Option<T>, E>`): the `Ok` payload is an optional cell
    /// whose tag (0 = `Some`, 1 = `None`) sits at `payload_offset`.
    OptionalResult,
    /// `T?`: tag 0 is `Some(T)`, tag 1 is `None`.
    Option,
    /// `(i32?)?`: outer and inner tags are each 0 = `Some`, 1 = `None`.
    NestedOption,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Scalar {
    Bool = 1,
    I8 = 2,
    I16 = 3,
    I32 = 4,
    I64 = 5,
    U8 = 6,
    U16 = 7,
    U32 = 8,
    U64 = 9,
    F32 = 10,
    F64 = 11,
    Char = 12,
    Unit = 13,
    String = 14,
    ListBool = 15,
    ListChar = 16,
    ListI8 = 17,
    ListI16 = 18,
    ListI32 = 19,
    ListI64 = 20,
    ListU8 = 21,
    ListU16 = 22,
    ListU32 = 23,
    ListU64 = 24,
    ListF32 = 25,
    ListF64 = 26,
    ListString = 27,
    List2Bool = 28,
    List2Char = 29,
    List2I8 = 30,
    List2I16 = 31,
    List2I32 = 32,
    List2I64 = 33,
    List2U8 = 34,
    List2U16 = 35,
    List2U32 = 36,
    List2U64 = 37,
    List2F32 = 38,
    List2F64 = 39,
    List2String = 40,
    List3Bool = 41,
    List3Char = 42,
    List3I8 = 43,
    List3I16 = 44,
    List3I32 = 45,
    List3I64 = 46,
    List3U8 = 47,
    List3U16 = 48,
    List3U32 = 49,
    List3U64 = 50,
    List3F32 = 51,
    List3F64 = 52,
    List3String = 53,
    List4Bool = 54,
    List4Char = 55,
    List4I8 = 56,
    List4I16 = 57,
    List4I32 = 58,
    List4I64 = 59,
    List4U8 = 60,
    List4U16 = 61,
    List4U32 = 62,
    List4U64 = 63,
    List4F32 = 64,
    List4F64 = 65,
    List4String = 66,
    List5Bool = 67,
    List5Char = 68,
    List5I8 = 69,
    List5I16 = 70,
    List5I32 = 71,
    List5I64 = 72,
    List5U8 = 73,
    List5U16 = 74,
    List5U32 = 75,
    List5U64 = 76,
    List5F32 = 77,
    List5F64 = 78,
    List5String = 79,
    List6Bool = 80,
    List6Char = 81,
    List6I8 = 82,
    List6I16 = 83,
    List6I32 = 84,
    List6I64 = 85,
    List6U8 = 86,
    List6U16 = 87,
    List6U32 = 88,
    List6U64 = 89,
    List6F32 = 90,
    List6F64 = 91,
    List6String = 92,
    List7Bool = 93,
    List7Char = 94,
    List7I8 = 95,
    List7I16 = 96,
    List7I32 = 97,
    List7I64 = 98,
    List7U8 = 99,
    List7U16 = 100,
    List7U32 = 101,
    List7U64 = 102,
    List7F32 = 103,
    List7F64 = 104,
    List7String = 105,
    List8Bool = 106,
    List8Char = 107,
    List8I8 = 108,
    List8I16 = 109,
    List8I32 = 110,
    List8I64 = 111,
    List8U8 = 112,
    List8U16 = 113,
    List8U32 = 114,
    List8U64 = 115,
    List8F32 = 116,
    List8F64 = 117,
    List8String = 118,
    List9Bool = 119,
    List9Char = 120,
    List9I8 = 121,
    List9I16 = 122,
    List9I32 = 123,
    List9I64 = 124,
    List9U8 = 125,
    List9U16 = 126,
    List9U32 = 127,
    List9U64 = 128,
    List9F32 = 129,
    List9F64 = 130,
    List9String = 131,
    List10Bool = 132,
    List10Char = 133,
    List10I8 = 134,
    List10I16 = 135,
    List10I32 = 136,
    List10I64 = 137,
    List10U8 = 138,
    List10U16 = 139,
    List10U32 = 140,
    List10U64 = 141,
    List10F32 = 142,
    List10F64 = 143,
    List10String = 144,
    List11Bool = 145,
    List11Char = 146,
    List11I8 = 147,
    List11I16 = 148,
    List11I32 = 149,
    List11I64 = 150,
    List11U8 = 151,
    List11U16 = 152,
    List11U32 = 153,
    List11U64 = 154,
    List11F32 = 155,
    List11F64 = 156,
    List11String = 157,
    List12Bool = 158,
    List12Char = 159,
    List12I8 = 160,
    List12I16 = 161,
    List12I32 = 162,
    List12I64 = 163,
    List12U8 = 164,
    List12U16 = 165,
    List12U32 = 166,
    List12U64 = 167,
    List12F32 = 168,
    List12F64 = 169,
    List12String = 170,
    List13Bool = 171,
    List13Char = 172,
    List13I8 = 173,
    List13I16 = 174,
    List13I32 = 175,
    List13I64 = 176,
    List13U8 = 177,
    List13U16 = 178,
    List13U32 = 179,
    List13U64 = 180,
    List13F32 = 181,
    List13F64 = 182,
    List13String = 183,
    List14Bool = 184,
    List14Char = 185,
    List14I8 = 186,
    List14I16 = 187,
    List14I32 = 188,
    List14I64 = 189,
    List14U8 = 190,
    List14U16 = 191,
    List14U32 = 192,
    List14U64 = 193,
    List14F32 = 194,
    List14F64 = 195,
    List14String = 196,
    List15Bool = 197,
    List15Char = 198,
    List15I8 = 199,
    List15I16 = 200,
    List15I32 = 201,
    List15I64 = 202,
    List15U8 = 203,
    List15U16 = 204,
    List15U32 = 205,
    List15U64 = 206,
    List15F32 = 207,
    List15F64 = 208,
    List15String = 209,
    List16Bool = 210,
    List16Char = 211,
    List16I8 = 212,
    List16I16 = 213,
    List16I32 = 214,
    List16I64 = 215,
    List16U8 = 216,
    List16U16 = 217,
    List16U32 = 218,
    List16U64 = 219,
    List16F32 = 220,
    List16F64 = 221,
    List16String = 222,
    Enum8 = 223,
    Enum16 = 224,
    Enum32 = 225,
    Variant8 = 226,
    Variant16 = 227,
    Variant32 = 228,
}

impl Scalar {
    pub fn from_tag(tag: u8) -> Option<Self> {
        Some(match tag {
            1 => Self::Bool,
            2 => Self::I8,
            3 => Self::I16,
            4 => Self::I32,
            5 => Self::I64,
            6 => Self::U8,
            7 => Self::U16,
            8 => Self::U32,
            9 => Self::U64,
            10 => Self::F32,
            11 => Self::F64,
            12 => Self::Char,
            13 => Self::Unit,
            14 => Self::String,
            223 => Self::Enum8,
            224 => Self::Enum16,
            225 => Self::Enum32,
            226 => Self::Variant8,
            227 => Self::Variant16,
            228 => Self::Variant32,
            _ => return Self::from_list_tag(tag),
        })
    }

    fn from_list_tag(tag: u8) -> Option<Self> {
        Some(match tag {
            15 => Self::ListBool,
            16 => Self::ListChar,
            17 => Self::ListI8,
            18 => Self::ListI16,
            19 => Self::ListI32,
            20 => Self::ListI64,
            21 => Self::ListU8,
            22 => Self::ListU16,
            23 => Self::ListU32,
            24 => Self::ListU64,
            25 => Self::ListF32,
            26 => Self::ListF64,
            27 => Self::ListString,
            28 => Self::List2Bool,
            29 => Self::List2Char,
            30 => Self::List2I8,
            31 => Self::List2I16,
            32 => Self::List2I32,
            33 => Self::List2I64,
            34 => Self::List2U8,
            35 => Self::List2U16,
            36 => Self::List2U32,
            37 => Self::List2U64,
            38 => Self::List2F32,
            39 => Self::List2F64,
            40 => Self::List2String,
            41 => Self::List3Bool,
            42 => Self::List3Char,
            43 => Self::List3I8,
            44 => Self::List3I16,
            45 => Self::List3I32,
            46 => Self::List3I64,
            47 => Self::List3U8,
            48 => Self::List3U16,
            49 => Self::List3U32,
            50 => Self::List3U64,
            51 => Self::List3F32,
            52 => Self::List3F64,
            53 => Self::List3String,
            54 => Self::List4Bool,
            55 => Self::List4Char,
            56 => Self::List4I8,
            57 => Self::List4I16,
            58 => Self::List4I32,
            59 => Self::List4I64,
            60 => Self::List4U8,
            61 => Self::List4U16,
            62 => Self::List4U32,
            63 => Self::List4U64,
            64 => Self::List4F32,
            65 => Self::List4F64,
            66 => Self::List4String,
            67 => Self::List5Bool,
            68 => Self::List5Char,
            69 => Self::List5I8,
            70 => Self::List5I16,
            71 => Self::List5I32,
            72 => Self::List5I64,
            73 => Self::List5U8,
            74 => Self::List5U16,
            75 => Self::List5U32,
            76 => Self::List5U64,
            77 => Self::List5F32,
            78 => Self::List5F64,
            79 => Self::List5String,
            80 => Self::List6Bool,
            81 => Self::List6Char,
            82 => Self::List6I8,
            83 => Self::List6I16,
            84 => Self::List6I32,
            85 => Self::List6I64,
            86 => Self::List6U8,
            87 => Self::List6U16,
            88 => Self::List6U32,
            89 => Self::List6U64,
            90 => Self::List6F32,
            91 => Self::List6F64,
            92 => Self::List6String,
            93 => Self::List7Bool,
            94 => Self::List7Char,
            95 => Self::List7I8,
            96 => Self::List7I16,
            97 => Self::List7I32,
            98 => Self::List7I64,
            99 => Self::List7U8,
            100 => Self::List7U16,
            101 => Self::List7U32,
            102 => Self::List7U64,
            103 => Self::List7F32,
            104 => Self::List7F64,
            105 => Self::List7String,
            106 => Self::List8Bool,
            107 => Self::List8Char,
            108 => Self::List8I8,
            109 => Self::List8I16,
            110 => Self::List8I32,
            111 => Self::List8I64,
            112 => Self::List8U8,
            113 => Self::List8U16,
            114 => Self::List8U32,
            115 => Self::List8U64,
            116 => Self::List8F32,
            117 => Self::List8F64,
            118 => Self::List8String,
            119 => Self::List9Bool,
            120 => Self::List9Char,
            121 => Self::List9I8,
            122 => Self::List9I16,
            123 => Self::List9I32,
            124 => Self::List9I64,
            125 => Self::List9U8,
            126 => Self::List9U16,
            127 => Self::List9U32,
            128 => Self::List9U64,
            129 => Self::List9F32,
            130 => Self::List9F64,
            131 => Self::List9String,
            132 => Self::List10Bool,
            133 => Self::List10Char,
            134 => Self::List10I8,
            135 => Self::List10I16,
            136 => Self::List10I32,
            137 => Self::List10I64,
            138 => Self::List10U8,
            139 => Self::List10U16,
            140 => Self::List10U32,
            141 => Self::List10U64,
            142 => Self::List10F32,
            143 => Self::List10F64,
            144 => Self::List10String,
            145 => Self::List11Bool,
            146 => Self::List11Char,
            147 => Self::List11I8,
            148 => Self::List11I16,
            149 => Self::List11I32,
            150 => Self::List11I64,
            151 => Self::List11U8,
            152 => Self::List11U16,
            153 => Self::List11U32,
            154 => Self::List11U64,
            155 => Self::List11F32,
            156 => Self::List11F64,
            157 => Self::List11String,
            158 => Self::List12Bool,
            159 => Self::List12Char,
            160 => Self::List12I8,
            161 => Self::List12I16,
            162 => Self::List12I32,
            163 => Self::List12I64,
            164 => Self::List12U8,
            165 => Self::List12U16,
            166 => Self::List12U32,
            167 => Self::List12U64,
            168 => Self::List12F32,
            169 => Self::List12F64,
            170 => Self::List12String,
            171 => Self::List13Bool,
            172 => Self::List13Char,
            173 => Self::List13I8,
            174 => Self::List13I16,
            175 => Self::List13I32,
            176 => Self::List13I64,
            177 => Self::List13U8,
            178 => Self::List13U16,
            179 => Self::List13U32,
            180 => Self::List13U64,
            181 => Self::List13F32,
            182 => Self::List13F64,
            183 => Self::List13String,
            184 => Self::List14Bool,
            185 => Self::List14Char,
            186 => Self::List14I8,
            187 => Self::List14I16,
            188 => Self::List14I32,
            189 => Self::List14I64,
            190 => Self::List14U8,
            191 => Self::List14U16,
            192 => Self::List14U32,
            193 => Self::List14U64,
            194 => Self::List14F32,
            195 => Self::List14F64,
            196 => Self::List14String,
            197 => Self::List15Bool,
            198 => Self::List15Char,
            199 => Self::List15I8,
            200 => Self::List15I16,
            201 => Self::List15I32,
            202 => Self::List15I64,
            203 => Self::List15U8,
            204 => Self::List15U16,
            205 => Self::List15U32,
            206 => Self::List15U64,
            207 => Self::List15F32,
            208 => Self::List15F64,
            209 => Self::List15String,
            210 => Self::List16Bool,
            211 => Self::List16Char,
            212 => Self::List16I8,
            213 => Self::List16I16,
            214 => Self::List16I32,
            215 => Self::List16I64,
            216 => Self::List16U8,
            217 => Self::List16U16,
            218 => Self::List16U32,
            219 => Self::List16U64,
            220 => Self::List16F32,
            221 => Self::List16F64,
            222 => Self::List16String,
            _ => return None,
        })
    }

    pub fn width(self) -> u32 {
        if self.list_depth() > 0 || self == Self::String {
            return 12;
        }
        match self {
            Self::Enum8 | Self::Variant8 => 1,
            Self::Enum16 | Self::Variant16 => 2,
            Self::Enum32 | Self::Variant32 => 4,
            Self::Bool | Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 | Self::F32 | Self::Char => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
            Self::Unit => 0,
            Self::String => 12,
            _ => unreachable!("List width handled above"),
        }
    }

    /// Width of this field in the canonical WIT record representation.
    pub fn canonical_width(self) -> u32 {
        if self.list_depth() > 0 || self == Self::String {
            8
        } else {
            self.width()
        }
    }

    /// Alignment of this field in both the Memobits and canonical layouts.
    pub fn align(self) -> u32 {
        if self.list_depth() > 0 || self == Self::String {
            return 4;
        }
        match self {
            Self::Enum8 | Self::Variant8 => 1,
            Self::Enum16 | Self::Variant16 => 2,
            Self::Enum32 | Self::Variant32 => 4,
            Self::Bool | Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I64 | Self::U64 | Self::F64 => 8,
            Self::Unit => 1,
            Self::I32 | Self::U32 | Self::F32 | Self::Char => 4,
            Self::String => 4,
            _ => unreachable!("List alignment handled above"),
        }
    }

    pub fn list_element(self) -> Option<Self> {
        let depth = self.list_depth();
        if depth == 0 {
            return None;
        }
        let leaf = self.list_leaf()?;
        if depth == 1 {
            Some(leaf)
        } else {
            Self::list_variant(depth - 1, leaf)
        }
    }

    pub fn is_unit_enum(self) -> bool {
        matches!(self, Self::Enum8 | Self::Enum16 | Self::Enum32)
    }

    pub fn is_payload_enum(self) -> bool {
        matches!(self, Self::Variant8 | Self::Variant16 | Self::Variant32)
    }

    pub fn is_enum(self) -> bool {
        self.is_unit_enum() || self.is_payload_enum()
    }

    pub fn enum_cases_match_width(self, cases: &str) -> bool {
        if !self.is_unit_enum() {
            return false;
        }
        let count = cases.split('|').count();
        match self {
            Self::Enum8 => (1..=256).contains(&count),
            Self::Enum16 => (257..=65_536).contains(&count),
            Self::Enum32 => count > 65_536,
            _ => false,
        }
    }

    pub fn variant_cases_match_width(self, cases: &str) -> bool {
        if !self.is_payload_enum() {
            return false;
        }
        let count = cases.split('|').count();
        match self {
            Self::Variant8 => (1..=256).contains(&count),
            Self::Variant16 => (257..=65_536).contains(&count),
            Self::Variant32 => count > 65_536,
            _ => false,
        }
    }

    /// Payload descriptor grammar: `Case|Other:4|Final`, where `4` is the
    /// metadata scalar tag for `i32`.
    pub fn variant_layout(self, cases: &str) -> Option<VariantLayout> {
        if !self.variant_cases_match_width(cases) {
            return None;
        }
        let mut payload = None;
        let mut names = std::collections::HashSet::new();
        for case in cases.split('|') {
            let (name, scalar) = match case.split_once(':') {
                Some((name, tag)) => (name, Some(Self::from_tag(tag.parse().ok()?)?)),
                None => (case, None),
            };
            if !valid_case_name(name)
                || !names.insert(name)
                || scalar.is_some_and(|scalar| {
                    scalar == Self::Unit
                        || scalar == Self::String
                        || scalar.is_enum()
                        || scalar.list_element().is_some()
                })
            {
                return None;
            }
            if let Some(scalar) = scalar {
                if payload.is_some_and(|known| known != scalar) {
                    return None;
                }
                payload = Some(scalar);
            }
        }
        payload?;
        let tag_size = self.width();
        let payload_align = payload.map_or(1, Self::align);
        let payload_offset = align_up(tag_size, payload_align)?;
        let align = payload_align.max(tag_size);
        let size = align_up(
            payload_offset.checked_add(payload.map_or(0, Self::width))?,
            align,
        )?;
        let canonical_payload_offset = align_up(4, payload_align)?;
        let canonical_align = payload_align.max(4);
        let canonical_size = align_up(
            canonical_payload_offset.checked_add(payload.map_or(0, Self::width))?,
            canonical_align,
        )?;
        Some(VariantLayout {
            payload,
            payload_offset,
            size,
            align,
            canonical_payload_offset,
            canonical_size,
            canonical_align,
        })
    }

    pub fn as_list(self) -> Option<Self> {
        let depth = self.list_depth();
        let leaf = if depth == 0 { self } else { self.list_leaf()? };
        let next = if depth == 0 { 1 } else { depth.checked_add(1)? };
        Self::list_variant(next, leaf)
    }

    pub fn list_depth(self) -> u8 {
        let tag = self as u8;
        if (15..=222).contains(&tag) {
            (tag - 15) / 13 + 1
        } else {
            0
        }
    }

    pub fn list_leaf(self) -> Option<Self> {
        if self.list_depth() == 0 {
            return None;
        }
        Some(match (self as u8 - 15) % 13 {
            0 => Self::Bool,
            1 => Self::Char,
            2 => Self::I8,
            3 => Self::I16,
            4 => Self::I32,
            5 => Self::I64,
            6 => Self::U8,
            7 => Self::U16,
            8 => Self::U32,
            9 => Self::U64,
            10 => Self::F32,
            11 => Self::F64,
            12 => Self::String,
            _ => unreachable!(),
        })
    }

    fn list_variant(depth: u8, leaf: Self) -> Option<Self> {
        let index = match leaf {
            Self::Bool => 0,
            Self::Char => 1,
            Self::I8 => 2,
            Self::I16 => 3,
            Self::I32 => 4,
            Self::I64 => 5,
            Self::U8 => 6,
            Self::U16 => 7,
            Self::U32 => 8,
            Self::U64 => 9,
            Self::F32 => 10,
            Self::F64 => 11,
            Self::String => 12,
            _ => return None,
        };
        if !(1..=16).contains(&depth) {
            return None;
        }
        let tag = 15 + u16::from(depth - 1) * 13 + index;
        Self::from_list_tag(tag.try_into().ok()?)
    }
}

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

fn align_up(value: u32, align: u32) -> Option<u32> {
    value
        .checked_add(align.checked_sub(1)?)?
        .checked_div(align)?
        .checked_mul(align)
}

fn valid_case_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Metadata<'a> {
    pub family: Family,
    pub success: Scalar,
    pub payload_offset: u8,
    /// Offset of the inner payload for `OptionalResult` or a nested option;
    /// zero otherwise.
    pub inner_offset: u8,
    pub size: u32,
    pub error_id: u32,
    pub error_name: &'a str,
    /// Optional semicolon-separated `name,scalar,source_offset,canonical_offset`
    /// entries for supported fields in the declared Error record.
    pub error_fields: &'a str,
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

impl<'a> Metadata<'a> {
    pub fn encode(self) -> Option<Vec<u8>> {
        if !self.valid_for_version(VERSION) {
            return None;
        }
        let family = match self.family {
            Family::Result => 1,
            Family::OptionalResult => 2,
            Family::Option => 3,
            Family::NestedOption => 4,
        };
        let mut bytes = vec![
            VERSION,
            family,
            self.success as u8,
            self.payload_offset,
            self.inner_offset,
        ];
        bytes.extend(self.size.to_le_bytes());
        bytes.extend(self.error_id.to_le_bytes());
        bytes.extend(self.error_name.as_bytes());
        if !self.error_fields.is_empty() {
            bytes.push(0);
            bytes.extend(self.error_fields.as_bytes());
        }
        Some(bytes)
    }

    pub fn decode(bytes: &'a [u8]) -> Option<Self> {
        if !(HEADER_BYTES..=HEADER_BYTES + MAX_NAME_BYTES * 2 + 1).contains(&bytes.len()) {
            return None;
        }
        let [version, family, scalar, payload_offset, inner_offset] = bytes[..5] else {
            return None;
        };
        if !(2..=VERSION).contains(&version) {
            return None;
        }
        let body = &bytes[HEADER_BYTES..];
        let (error_name, error_fields) = if version >= 5 {
            match body.iter().position(|byte| *byte == 0) {
                Some(split) => (
                    std::str::from_utf8(&body[..split]).ok()?,
                    std::str::from_utf8(&body[split + 1..]).ok()?,
                ),
                None => (std::str::from_utf8(body).ok()?, ""),
            }
        } else {
            (std::str::from_utf8(body).ok()?, "")
        };
        let metadata = Self {
            family: match family {
                1 => Family::Result,
                2 => Family::OptionalResult,
                3 => Family::Option,
                4 if version >= 3 => Family::NestedOption,
                _ => return None,
            },
            success: Scalar::from_tag(scalar)?,
            payload_offset,
            inner_offset,
            size: u32::from_le_bytes(bytes[5..9].try_into().ok()?),
            error_id: u32::from_le_bytes(bytes[9..13].try_into().ok()?),
            error_name,
            error_fields,
        };
        if metadata.success == Scalar::Unit && version < 4 {
            return None;
        }
        if metadata.family == Family::NestedOption && version < 4 && metadata.success != Scalar::I32
        {
            return None;
        }
        if metadata.family == Family::NestedOption
            && version < 6
            && (u32::from(metadata.payload_offset) + u32::from(metadata.inner_offset))
                / metadata.success.width().max(1)
                != 2
        {
            return None;
        }
        metadata.valid_for_version(version).then_some(metadata)
    }

    fn valid_for_version(self, version: u8) -> bool {
        let offset = u32::from(self.payload_offset);
        if self.success.list_element().is_some() {
            return false;
        }
        if self.family == Family::NestedOption {
            let width = self.success.width();
            let nested_payload_offset = u32::from(self.inner_offset);
            let depth = (offset + nested_payload_offset) / width.max(1);
            let max_depth = if version >= 12 {
                MAX_NESTED_OPTION_DEPTH
            } else {
                16
            };
            return width != 0
                && u32::from(self.payload_offset) == width
                && nested_payload_offset >= width
                && nested_payload_offset.is_multiple_of(width)
                && (2..=max_depth).contains(&depth)
                && self.size == width * (depth + 1)
                && self.error_id == 0
                && self.error_name.is_empty()
                && self.error_fields.is_empty();
        }
        if self.success == Scalar::Unit {
            return self.family == Family::Result
                && self.payload_offset == 4
                && self.inner_offset == 0
                && self.size >= 4 + ERROR_ID_BYTES + 4
                && self.size.is_multiple_of(4)
                && self.error_id != 0
                && (1..=MAX_NAME_BYTES).contains(&self.error_name.len())
                && !self
                    .error_name
                    .chars()
                    .any(|ch| ch.is_control() || matches!(ch, '\u{2028}' | '\u{2029}'))
                && valid_error_fields(
                    self.error_fields,
                    self.size - u32::from(self.payload_offset),
                    version >= 7,
                    version >= 8,
                    version >= 9,
                    version >= 10,
                    version >= 11,
                    version >= 12,
                );
        }
        if self.family == Family::Option {
            return offset == self.success.width()
                && self.inner_offset == 0
                && self.size >= offset + self.success.width()
                && self.size.is_multiple_of(offset)
                && self.error_id == 0
                && self.error_name.is_empty()
                && self.error_fields.is_empty();
        }
        matches!(offset, 4 | 8)
            && offset >= self.success.width()
            && match self.family {
                Family::Result => self.inner_offset == 0,
                Family::OptionalResult => {
                    u32::from(self.inner_offset) == self.success.width()
                        && self.size >= offset + u32::from(self.inner_offset) + self.success.width()
                }
                Family::Option | Family::NestedOption => unreachable!("handled above"),
            }
            && self.size >= offset + ERROR_ID_BYTES + 4
            && self.size.is_multiple_of(offset)
            && self.error_id != 0
            && (1..=MAX_NAME_BYTES).contains(&self.error_name.len())
            && !self
                .error_name
                .chars()
                .any(|ch| ch.is_control() || matches!(ch, '\u{2028}' | '\u{2029}'))
            && valid_error_fields(
                self.error_fields,
                self.size - offset,
                version >= 7,
                version >= 8,
                version >= 9,
                version >= 10,
                version >= 11,
                version >= 12,
            )
    }
}

fn valid_error_fields(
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

fn valid_case_list(cases: &str) -> bool {
    let mut names = std::collections::HashSet::new();
    !cases.is_empty()
        && cases
            .split('|')
            .all(|case| valid_case_name(case) && names.insert(case))
}

/// Outcome adapter metadata bound to one exact core Wasm export alias.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LibraryMetadata<'a> {
    pub alias: &'a str,
    pub outcome: Metadata<'a>,
}

impl<'a> LibraryMetadata<'a> {
    /// Encode a whole library export table. Each entry contains an exact alias
    /// and a normal outcome record, so names cannot accidentally share ABI
    /// metadata.
    pub fn encode_all(items: &[Self]) -> Option<Vec<u8>> {
        let count: u16 = items.len().try_into().ok()?;
        let mut bytes = vec![LIBRARY_VERSION];
        bytes.extend(count.to_le_bytes());
        for (index, item) in items.iter().enumerate() {
            if item.alias.is_empty()
                || item.alias.len() > MAX_NAME_BYTES
                || item.alias.bytes().any(|byte| byte == 0)
                || items[..index]
                    .iter()
                    .any(|previous| previous.alias == item.alias)
            {
                return None;
            }
            let alias_len: u16 = item.alias.len().try_into().ok()?;
            if item.outcome.family == Family::NestedOption {
                return None;
            }
            let encoded = item.outcome.encode()?;
            let outcome_len: u16 = encoded.len().try_into().ok()?;
            bytes.extend(alias_len.to_le_bytes());
            bytes.extend(item.alias.as_bytes());
            bytes.extend(outcome_len.to_le_bytes());
            bytes.extend(encoded);
        }
        Some(bytes)
    }

    /// Decode a library export table, rejecting unsupported versions,
    /// malformed records, duplicate aliases, and trailing bytes.
    pub fn decode_all(bytes: &'a [u8]) -> Option<Vec<Self>> {
        if bytes.len() < 3 || bytes[0] != LIBRARY_VERSION {
            return None;
        }
        let count = u16::from_le_bytes(bytes[1..3].try_into().ok()?) as usize;
        if count > bytes.len().saturating_sub(3) / 6 {
            return None;
        }
        let mut cursor = 3;
        let mut items = Vec::with_capacity(count.min(256));
        let mut aliases = std::collections::HashSet::with_capacity(count.min(256));
        for _ in 0..count {
            let alias_len = read_u16(bytes, &mut cursor)? as usize;
            if alias_len == 0 || alias_len > MAX_NAME_BYTES {
                return None;
            }
            let alias = std::str::from_utf8(take(bytes, &mut cursor, alias_len)?).ok()?;
            if alias.bytes().any(|byte| byte == 0) || !aliases.insert(alias) {
                return None;
            }
            let outcome_len = read_u16(bytes, &mut cursor)? as usize;
            let outcome_bytes = take(bytes, &mut cursor, outcome_len)?;
            let outcome = Metadata::decode(outcome_bytes)?;
            if outcome.family == Family::NestedOption {
                return None;
            }
            items.push(Self { alias, outcome });
        }
        (cursor == bytes.len()).then_some(items)
    }
}

fn take<'a>(bytes: &'a [u8], cursor: &mut usize, len: usize) -> Option<&'a [u8]> {
    let end = cursor.checked_add(len)?;
    let result = bytes.get(*cursor..end)?;
    *cursor = end;
    Some(result)
}

fn read_u16(bytes: &[u8], cursor: &mut usize) -> Option<u16> {
    Some(u16::from_le_bytes(take(bytes, cursor, 2)?.try_into().ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn standalone_option_metadata_round_trips_and_rejects_invalid_shapes() {
        for scalar in [Scalar::Bool, Scalar::I16, Scalar::Char, Scalar::I64] {
            let width = scalar.width();
            let metadata = Metadata {
                family: Family::Option,
                success: scalar,
                payload_offset: width as u8,
                inner_offset: 0,
                size: width * 2,
                error_id: 0,
                error_name: "",
                error_fields: "",
            };
            let encoded = metadata.encode().unwrap();
            assert_eq!(encoded.len(), HEADER_BYTES);
            assert_eq!(Metadata::decode(&encoded), Some(metadata));
            assert!(Metadata {
                error_id: 1,
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata {
                error_name: "Error",
                error_fields: "",
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata {
                inner_offset: 1,
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata {
                size: width,
                ..metadata
            }
            .encode()
            .is_none());
        }
    }

    #[test]
    fn nested_scalar_option_metadata_round_trips_supported_layouts() {
        for success in [
            Scalar::Bool,
            Scalar::I8,
            Scalar::I16,
            Scalar::I32,
            Scalar::I64,
            Scalar::U8,
            Scalar::U16,
            Scalar::U32,
            Scalar::U64,
            Scalar::F32,
            Scalar::F64,
            Scalar::Char,
        ] {
            let width = success.width() as u8;
            let metadata = Metadata {
                family: Family::NestedOption,
                success,
                payload_offset: width,
                inner_offset: width,
                size: u32::from(width) * 3,
                error_id: 0,
                error_name: "",
                error_fields: "",
            };
            let encoded = metadata.encode().unwrap();
            assert_eq!(encoded[0], VERSION);
            assert_eq!(Metadata::decode(&encoded), Some(metadata));
            for invalid in [
                Metadata {
                    success: Scalar::Unit,
                    ..metadata
                },
                Metadata {
                    payload_offset: width.saturating_add(1),
                    ..metadata
                },
                Metadata {
                    inner_offset: width.saturating_add(1),
                    ..metadata
                },
                Metadata {
                    size: metadata.size + 1,
                    ..metadata
                },
                Metadata {
                    error_id: 1,
                    ..metadata
                },
            ] {
                assert!(invalid.encode().is_none());
            }
            let mut invalid_version = encoded.clone();
            invalid_version[0] = 2;
            assert!(Metadata::decode(&invalid_version).is_none());
            let mut legacy_nested = encoded.clone();
            legacy_nested[0] = 3;
            assert_eq!(
                Metadata::decode(&legacy_nested).is_some(),
                success == Scalar::I32
            );
            let mut legacy_nested_v4 = encoded.clone();
            legacy_nested_v4[0] = 4;
            assert_eq!(Metadata::decode(&legacy_nested_v4), Some(metadata));
        }
    }

    #[test]
    fn deep_nested_option_metadata_is_bounded_and_versioned() {
        let success = Scalar::I64;
        let width = success.width();
        for depth in 2..=MAX_NESTED_OPTION_DEPTH {
            let metadata = Metadata {
                family: Family::NestedOption,
                success,
                payload_offset: width as u8,
                inner_offset: ((depth - 1) * width) as u8,
                size: (depth + 1) * width,
                error_id: 0,
                error_name: "",
                error_fields: "",
            };
            let encoded = metadata.encode().unwrap();
            assert_eq!(Metadata::decode(&encoded), Some(metadata));
            if depth > 16 {
                let mut v11 = encoded.clone();
                v11[0] = 11;
                assert!(Metadata::decode(&v11).is_none());
            }
            if depth > 2 {
                for old_version in [3, 4, 5] {
                    let mut legacy = encoded.clone();
                    legacy[0] = old_version;
                    assert!(Metadata::decode(&legacy).is_none());
                }
            }
        }
        let too_deep = Metadata {
            family: Family::NestedOption,
            success,
            payload_offset: width as u8,
            inner_offset: u8::MAX,
            size: (MAX_NESTED_OPTION_DEPTH + 3) * width,
            error_id: 0,
            error_name: "",
            error_fields: "",
        };
        assert!(too_deep.encode().is_none());
        let too_deep_i32 = Metadata {
            family: Family::NestedOption,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: (MAX_NESTED_OPTION_DEPTH * 4) as u8,
            size: (MAX_NESTED_OPTION_DEPTH + 2) * 4,
            error_id: 0,
            error_name: "",
            error_fields: "",
        };
        assert!(too_deep_i32.encode().is_none());
    }

    #[test]
    fn version_two_metadata_remains_decodable() {
        let metadata = Metadata {
            family: Family::Option,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: 0,
            size: 8,
            error_id: 0,
            error_name: "",
            error_fields: "",
        };
        let mut encoded = metadata.encode().unwrap();
        encoded[0] = 2;
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
    }

    #[test]
    fn unit_result_metadata_is_version_four_only() {
        let metadata = Metadata {
            family: Family::Result,
            success: Scalar::Unit,
            payload_offset: 4,
            inner_offset: 0,
            size: 12,
            error_id: 9,
            error_name: "Error",
            error_fields: "",
        };
        let encoded = metadata.encode().unwrap();
        assert_eq!(encoded[0], VERSION);
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
        for old_version in [2, 3] {
            let mut old = encoded.clone();
            old[0] = old_version;
            assert!(Metadata::decode(&old).is_none());
        }
        let mut v4 = encoded.clone();
        v4[0] = 4;
        assert_eq!(
            Metadata::decode(&v4),
            Some(Metadata {
                error_fields: "",
                ..metadata
            })
        );
        assert!(Metadata {
            family: Family::OptionalResult,
            ..metadata
        }
        .encode()
        .is_none());
        assert!(Metadata {
            payload_offset: 8,
            ..metadata
        }
        .encode()
        .is_none());
    }

    #[test]
    fn error_outcome_metadata_still_requires_error_identity_and_name() {
        for family in [Family::Result, Family::OptionalResult] {
            let metadata = Metadata {
                family,
                success: Scalar::I32,
                payload_offset: 4,
                inner_offset: if family == Family::OptionalResult {
                    4
                } else {
                    0
                },
                size: 12,
                error_id: 1,
                error_name: "Error",
                error_fields: "",
            };
            let encoded = metadata.encode().unwrap();
            assert_eq!(Metadata::decode(&encoded), Some(metadata));
            assert!(Metadata {
                error_id: 0,
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata {
                error_name: "",
                error_fields: "",
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata::decode(&encoded[..HEADER_BYTES]).is_none());
        }
    }

    #[test]
    fn derived_error_field_schema_round_trips_and_rejects_bad_offsets() {
        let metadata = Metadata {
            family: Family::Result,
            success: Scalar::I32,
            payload_offset: 8,
            inner_offset: 0,
            size: 32,
            error_id: 19,
            error_name: "pkg::module::Derived",
            error_fields: "code,8,4,0;stage,3,8,4;observed,5,16,8",
        };
        let encoded = metadata.encode().unwrap();
        assert_eq!(encoded[0], VERSION);
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
        assert_eq!(
            parse_error_fields(metadata.error_fields).unwrap(),
            [
                ErrorField {
                    name: "code",
                    scalar: Scalar::U32,
                    source_offset: 4,
                    canonical_offset: 0,
                    enum_cases: None,
                },
                ErrorField {
                    name: "stage",
                    scalar: Scalar::I16,
                    source_offset: 8,
                    canonical_offset: 4,
                    enum_cases: None,
                },
                ErrorField {
                    name: "observed",
                    scalar: Scalar::I64,
                    source_offset: 16,
                    canonical_offset: 8,
                    enum_cases: None,
                },
            ]
        );
        assert!(Metadata {
            error_fields: "code,8,4,0;stage,3,8,8;observed,5,16,4",
            ..metadata
        }
        .encode()
        .is_none());
        assert!(Metadata {
            error_fields: "stage,3,8,0",
            ..metadata
        }
        .encode()
        .is_none());
        assert!(Metadata {
            error_fields: "code,8,28,0",
            ..metadata
        }
        .encode()
        .is_none());

        let string_metadata = Metadata {
            error_fields: "code,8,4,0;message,14,8,4",
            ..metadata
        };
        assert_eq!(
            Metadata::decode(&string_metadata.encode().unwrap()),
            Some(string_metadata)
        );
        assert!(Metadata {
            error_fields: "code,8,4,0;message,14,8,2",
            ..string_metadata
        }
        .encode()
        .is_none());

        let nested_metadata = Metadata {
            error_fields: "code,8,4,0;detail.message,14,8,4;detail.count,3,20,12",
            size: 32,
            ..metadata
        };
        assert_eq!(
            Metadata::decode(&nested_metadata.encode().unwrap()),
            Some(nested_metadata)
        );
        let array_metadata = Metadata {
            error_fields: "code,8,4,0;items.0.label,14,8,4;items.0.count,7,20,12;items.1.label,14,24,16;items.1.count,7,36,24",
            size: 48,
            ..metadata
        };
        let encoded_array = array_metadata.encode().unwrap();
        assert_eq!(Metadata::decode(&encoded_array), Some(array_metadata));
        let mut legacy_array = encoded_array;
        legacy_array[0] = 6;
        assert!(Metadata::decode(&legacy_array).is_none());
        let list_metadata = Metadata {
            error_fields: "code,8,4,0;values,23,8,4",
            size: 32,
            ..metadata
        };
        let encoded_list = list_metadata.encode().unwrap();
        assert_eq!(Metadata::decode(&encoded_list), Some(list_metadata));
        let mut legacy_list = encoded_list;
        legacy_list[0] = 7;
        assert!(Metadata::decode(&legacy_list).is_none());
        legacy_list[0] = 8;
        assert_eq!(Metadata::decode(&legacy_list), Some(list_metadata));
        let string_list_metadata = Metadata {
            error_fields: "code,8,4,0;values,27,8,4",
            size: 32,
            ..metadata
        };
        let mut legacy_string_list = string_list_metadata.encode().unwrap();
        legacy_string_list[0] = 8;
        assert!(Metadata::decode(&legacy_string_list).is_none());
        legacy_string_list[0] = 9;
        assert_eq!(
            Metadata::decode(&legacy_string_list),
            Some(string_list_metadata)
        );
        for list_scalar in [
            Scalar::ListBool,
            Scalar::ListChar,
            Scalar::ListI8,
            Scalar::ListI16,
            Scalar::ListI32,
            Scalar::ListI64,
            Scalar::ListU8,
            Scalar::ListU16,
            Scalar::ListU32,
            Scalar::ListU64,
            Scalar::ListF32,
            Scalar::ListF64,
            Scalar::ListString,
        ] {
            let schema = format!("code,8,4,0;values,{},8,4", list_scalar as u8);
            let encoded = Metadata {
                error_fields: &schema,
                ..list_metadata
            }
            .encode()
            .unwrap();
            assert_eq!(Metadata::decode(&encoded).unwrap().error_fields, schema);
            assert_eq!(
                list_scalar.list_element().unwrap().as_list(),
                Some(list_scalar)
            );
        }
        let recursive_scalar = Scalar::ListU32.as_list().unwrap();
        let recursive_schema = format!("code,8,4,0;values,{},8,4", recursive_scalar as u8);
        let recursive_metadata = Metadata {
            error_fields: &recursive_schema,
            ..list_metadata
        };
        let encoded_recursive = recursive_metadata.encode().unwrap();
        assert_eq!(
            Metadata::decode(&encoded_recursive),
            Some(recursive_metadata)
        );
        let mut legacy_recursive = encoded_recursive;
        legacy_recursive[0] = 9;
        assert!(Metadata::decode(&legacy_recursive).is_none());

        for leaf in [
            Scalar::Bool,
            Scalar::Char,
            Scalar::I8,
            Scalar::I16,
            Scalar::I32,
            Scalar::I64,
            Scalar::U8,
            Scalar::U16,
            Scalar::U32,
            Scalar::U64,
            Scalar::F32,
            Scalar::F64,
            Scalar::String,
        ] {
            let mut scalar = leaf.as_list().unwrap();
            for depth in 1..=16 {
                assert_eq!(scalar.list_depth(), depth);
                assert_eq!(scalar.list_leaf(), Some(leaf));
                let schema = format!("code,8,4,0;values,{},8,4", scalar as u8);
                let metadata = Metadata {
                    error_fields: &schema,
                    ..list_metadata
                };
                assert_eq!(
                    Metadata::decode(&metadata.encode().unwrap()),
                    Some(metadata)
                );
                if depth < 16 {
                    scalar = scalar.as_list().unwrap();
                } else {
                    assert_eq!(scalar.as_list(), None);
                }
            }
        }
        assert!(Metadata {
            success: Scalar::ListU32,
            ..list_metadata
        }
        .encode()
        .is_none());
        for invalid_path in [".message", "detail.", "detail..message"] {
            assert!(Metadata {
                error_fields: match invalid_path {
                    ".message" => "code,8,4,0;.message,14,8,4",
                    "detail." => "code,8,4,0;detail.,14,8,4",
                    _ => "code,8,4,0;detail..message,14,8,4",
                },
                ..nested_metadata
            }
            .encode()
            .is_none());
        }
    }

    #[test]
    fn unit_enum_error_fields_require_v11_and_preserve_case_names() {
        let schema = "code,8,4,0;stage,223,8,4,Queued|InFlight|Done";
        let metadata = Metadata {
            family: Family::Result,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: 0,
            size: 16,
            error_id: 7,
            error_name: "pkg::mod::Derived",
            error_fields: schema,
        };
        let encoded = metadata.encode().unwrap();
        assert_eq!(encoded[0], 12);
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
        let fields = parse_error_fields(schema).unwrap();
        assert_eq!(fields[1].scalar, Scalar::Enum8);
        assert_eq!(fields[1].enum_cases, Some("Queued|InFlight|Done"));

        let mut v11 = encoded.clone();
        v11[0] = 11;
        assert_eq!(Metadata::decode(&v11), Some(metadata));
        let mut old = encoded;
        old[0] = 10;
        assert!(Metadata::decode(&old).is_none());
    }

    #[test]
    fn payload_enum_error_fields_require_v12_and_validate_layout() {
        let schema = "code,8,4,0;stage,226,8,4,Queued|InFlight:4|Done";
        let metadata = Metadata {
            family: Family::Result,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: 0,
            size: 20,
            error_id: 7,
            error_name: "pkg::mod::Derived",
            error_fields: schema,
        };
        let encoded = metadata.encode().unwrap();
        assert_eq!(encoded[0], 12);
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
        let fields = parse_error_fields(schema).unwrap();
        assert_eq!(fields[1].scalar, Scalar::Variant8);
        assert_eq!(fields[1].source_width(), 8);
        assert_eq!(fields[1].canonical_width(), 8);
        assert_eq!(
            fields[1]
                .scalar
                .variant_layout(fields[1].enum_cases.unwrap()),
            Some(VariantLayout {
                payload: Some(Scalar::I32),
                payload_offset: 4,
                size: 8,
                align: 4,
                canonical_payload_offset: 4,
                canonical_size: 8,
                canonical_align: 4,
            })
        );

        let mut v11 = encoded.clone();
        v11[0] = 11;
        assert!(Metadata::decode(&v11).is_none());
        for invalid in [
            "code,8,4,0;stage,226,8,4,Queued|InFlight:4|Done:8",
            "code,8,4,0;stage,226,8,4,Queued|InFlight:13|Done",
            "code,8,4,0;stage,226,8,4,Queued|Queued:4",
        ] {
            assert!(Metadata {
                error_fields: invalid,
                ..metadata
            }
            .encode()
            .is_none());
        }
    }

    #[test]
    fn library_metadata_is_versioned_and_bound_to_exact_unique_aliases() {
        let outcome = Metadata {
            family: Family::Result,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: 0,
            size: 12,
            error_id: 7,
            error_name: "Error",
            error_fields: "",
        };
        let records = [
            LibraryMetadata {
                alias: "pkg::first",
                outcome,
            },
            LibraryMetadata {
                alias: "renamed",
                outcome: Metadata {
                    family: Family::Option,
                    success: Scalar::Bool,
                    payload_offset: 1,
                    inner_offset: 0,
                    size: 2,
                    error_id: 0,
                    error_name: "",
                    error_fields: "",
                },
            },
        ];
        let bytes = LibraryMetadata::encode_all(&records).unwrap();
        assert_eq!(bytes[0], LIBRARY_VERSION);
        assert_eq!(LibraryMetadata::decode_all(&bytes), Some(records.to_vec()));
        assert!(LibraryMetadata::encode_all(&[records[0], records[0]]).is_none());
        let mut bad_version = bytes.clone();
        bad_version[0] = LIBRARY_VERSION + 1;
        assert!(LibraryMetadata::decode_all(&bad_version).is_none());
        let mut trailing = bytes;
        trailing.push(0);
        assert!(LibraryMetadata::decode_all(&trailing).is_none());
    }
}
