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
fn only_current_metadata_is_decodable() {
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
    for version in 0..=u8::MAX {
        encoded[0] = version;
        assert_eq!(
            Metadata::decode(&encoded),
            (version == VERSION).then_some(metadata)
        );
    }
}

#[test]
fn unit_result_metadata_requires_current_version() {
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
    assert!(Metadata::decode(&v4).is_none());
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
    assert!(Metadata::decode(&legacy_list).is_none());
    let string_list_metadata = Metadata {
        error_fields: "code,8,4,0;values,27,8,4",
        size: 32,
        ..metadata
    };
    let mut legacy_string_list = string_list_metadata.encode().unwrap();
    legacy_string_list[0] = 8;
    assert!(Metadata::decode(&legacy_string_list).is_none());
    legacy_string_list[0] = 9;
    assert!(Metadata::decode(&legacy_string_list).is_none());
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
fn unit_enum_error_fields_preserve_case_names() {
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
    assert!(Metadata::decode(&v11).is_none());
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

#[test]
fn frozen_v12_option_i32_metadata() {
    // Handwritten header, independent of the current version and enum tags.
    const BYTES: [u8; 13] = [12, 3, 4, 4, 0, 8, 0, 0, 0, 0, 0, 0, 0];
    let expected = Metadata {
        family: Family::Option,
        success: Scalar::I32,
        payload_offset: 4,
        inner_offset: 0,
        size: 8,
        error_id: 0,
        error_name: "",
        error_fields: "",
    };
    assert_eq!(Metadata::decode(&BYTES), Some(expected));
    assert_eq!(expected.encode().unwrap(), BYTES);
    for end in 0..BYTES.len() {
        assert!(Metadata::decode(&BYTES[..end]).is_none());
    }
    for (index, byte) in [
        (0, 11),
        (0, 13),
        (1, 0),
        (2, 0),
        (3, 2),
        (4, 4),
        (5, 7),
        (9, 1),
    ] {
        let mut invalid = BYTES;
        invalid[index] = byte;
        assert!(Metadata::decode(&invalid).is_none(), "{invalid:?}");
    }
}
