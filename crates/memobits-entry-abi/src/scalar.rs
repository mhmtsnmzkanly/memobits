use crate::error_fields::{align_up, valid_case_name};
use crate::VariantLayout;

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
    OwnedString,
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
