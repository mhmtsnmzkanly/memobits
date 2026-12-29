use super::*;
use crate::codec::{append_custom_section, custom_sections};

#[derive(Default)]
struct MockAllocator {
    direct_accesses: usize,
    buffered: bool,
    fail_write_number: Option<usize>,
    reads: usize,
    largest_io: usize,
    writes: usize,
    limit: Option<usize>,
    released: Vec<(usize, u32)>,
    fail_release: Option<u32>,
    bad_reply: Option<(usize, u32)>,
}

struct Guest([Vec<u8>; 2], MockAllocator);

impl Guest {
    fn new(memories: [Vec<u8>; 2]) -> Self {
        Self(memories, MockAllocator::default())
    }
}

impl GuestMemory for Guest {
    type Memory = usize;
    type Allocator = ();

    fn direct_memory(&self) -> Option<DirectMemory<Self>> {
        if self.1.buffered {
            return None;
        }
        Some(|guest, memory| {
            guest.1.direct_accesses += 1;
            &mut guest.0[memory]
        })
    }

    fn data_size(&self, memory: Self::Memory) -> usize {
        self.0[memory].len()
    }

    fn read(&mut self, memory: Self::Memory, address: u32, bytes: &mut [u8]) -> Result<(), String> {
        self.1.reads += 1;
        self.1.largest_io = self.1.largest_io.max(bytes.len());
        let start = address as usize;
        bytes.copy_from_slice(
            self.0[memory]
                .get(start..start + bytes.len())
                .ok_or("read outside mock memory")?,
        );
        Ok(())
    }

    fn write(&mut self, memory: Self::Memory, address: u32, bytes: &[u8]) -> Result<(), String> {
        self.1.writes += 1;
        self.1.largest_io = self.1.largest_io.max(bytes.len());
        if self.1.fail_write_number == Some(self.1.writes) {
            return Err("mock write refused".into());
        }
        let start = address as usize;
        self.0[memory]
            .get_mut(start..start + bytes.len())
            .ok_or("write outside mock memory")?
            .copy_from_slice(bytes);
        Ok(())
    }

    fn reserve(
        &mut self,
        memory: Self::Memory,
        _reserve: Self::Allocator,
        length: u32,
    ) -> Result<u32, String> {
        let bytes = &mut self.0[memory];
        if let Some((at, block)) = self.1.bad_reply {
            if bytes.len() == at {
                return Ok(block);
            }
        }
        if self
            .1
            .limit
            .is_some_and(|limit| bytes.len() + length as usize + 8 > limit)
        {
            return Err("mock allocation refused".into());
        }
        let block = u32::try_from(bytes.len()).map_err(|_| "mock memory too large")?;
        bytes.resize(bytes.len() + length as usize + 8, 0);
        bytes[block as usize..block as usize + 4].copy_from_slice(&length.to_le_bytes());
        Ok(block)
    }

    fn release(
        &mut self,
        memory: Self::Memory,
        _release: Self::Allocator,
        block: u32,
    ) -> Result<(), String> {
        self.1.released.push((memory, block));
        if self.1.fail_release == Some(block) {
            return Err("mock release refused".into());
        }
        Ok(())
    }
}

#[test]
fn borrowed_string_option_rehomes_its_view_into_the_callers_source() {
    let mut guest = Guest::new([vec![0; 128], vec![0; 128]]);
    let put_u32 = |memory: &mut [u8], address: usize, value: u32| {
        memory[address..address + 4].copy_from_slice(&value.to_le_bytes());
    };
    // Callee's copied String begins at 80. Its returned view is bytes 4..7.
    put_u32(&mut guest.0[0], 16, 80);
    put_u32(&mut guest.0[0], 20, 10);
    put_u32(&mut guest.0[0], 32, 84);
    put_u32(&mut guest.0[0], 36, 3);
    guest.0[0][48] = 0;
    put_u32(&mut guest.0[0], 52, 32);
    // Caller has the original String at 90 and gives the bridge a view cell.
    put_u32(&mut guest.0[1], 16, 90);
    put_u32(&mut guest.0[1], 20, 10);

    rehome_borrowed_string_option(&mut guest, 0, 48, 32, 16, 1, 48, 64, 16).unwrap();

    assert_eq!(guest.0[1][48], 0);
    assert_eq!(
        u32::from_le_bytes(guest.0[1][52..56].try_into().unwrap()),
        64
    );
    assert_eq!(
        u32::from_le_bytes(guest.0[1][64..68].try_into().unwrap()),
        94
    );
    assert_eq!(
        u32::from_le_bytes(guest.0[1][68..72].try_into().unwrap()),
        3
    );
    assert_eq!(
        u32::from_le_bytes(guest.0[1][72..76].try_into().unwrap()),
        0
    );

    guest.0[0][48] = 1;
    rehome_borrowed_string_option(&mut guest, 0, 48, 32, 16, 1, 80, 96, 16).unwrap();
    assert_eq!(guest.0[1][80], 1);
    assert_eq!(&guest.0[1][84..88], &[0; 4]);
    assert_eq!(&guest.0[1][96..108], &[0; 12]);
}

#[test]
fn nested_borrowed_string_option_rehomes_each_option_tag() {
    let mut guest = Guest::new([vec![0; 128], vec![0; 128]]);
    let put_u32 = |memory: &mut [u8], address: usize, value: u32| {
        memory[address..address + 4].copy_from_slice(&value.to_le_bytes());
    };
    put_u32(&mut guest.0[0], 16, 80);
    put_u32(&mut guest.0[0], 20, 10);
    put_u32(&mut guest.0[0], 32, 84);
    put_u32(&mut guest.0[0], 36, 3);
    guest.0[0][48] = 0;
    guest.0[0][52] = 0;
    put_u32(&mut guest.0[0], 56, 32);
    put_u32(&mut guest.0[1], 16, 90);
    put_u32(&mut guest.0[1], 20, 10);

    rehome_borrowed_string_option_chain(&mut guest, 0, 48, 32, 16, 1, 48, 64, 16, 2).unwrap();
    assert_eq!(&guest.0[1][48..56], &[0, 0, 0, 0, 0, 0, 0, 0]);
    assert_eq!(
        u32::from_le_bytes(guest.0[1][56..60].try_into().unwrap()),
        64
    );
    assert_eq!(
        u32::from_le_bytes(guest.0[1][64..68].try_into().unwrap()),
        94
    );
    assert_eq!(
        u32::from_le_bytes(guest.0[1][68..72].try_into().unwrap()),
        3
    );

    guest.0[0][52] = 1;
    rehome_borrowed_string_option_chain(&mut guest, 0, 48, 32, 16, 1, 80, 96, 16, 2).unwrap();
    assert_eq!(&guest.0[1][80..88], &[0, 0, 0, 0, 1, 0, 0, 0]);
    assert_eq!(&guest.0[1][96..108], &[0; 12]);

    guest.0[0][48] = 1;
    rehome_borrowed_string_option_chain(&mut guest, 0, 48, 32, 16, 1, 48, 64, 16, 2).unwrap();
    assert_eq!(&guest.0[1][48..56], &[1, 0, 0, 0, 0, 0, 0, 0]);
    assert_eq!(&guest.0[1][64..76], &[0; 12]);
}

fn sample() -> PackageInterface {
    PackageInterface::new(
        PackageIdentity {
            name: "math".into(),
            version: Some("1.2.3".into()),
        },
        vec![PackageExport {
            alias: "add".into(),
            target: "ops::add".into(),
            signature: FunctionSignature {
                parameters: vec![
                    Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::I32,
                    },
                    Parameter {
                        access: ParameterAccess::Borrow,
                        ty: ValueType::U32,
                    },
                ],
                result: Some(ValueType::I64),
            },
        }],
    )
    .unwrap()
}

#[test]
fn borrowed_string_results_have_a_versioned_source_parameter() {
    let interface = PackageInterface::new(
        PackageIdentity {
            name: "borrowed_text".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "prefix".into(),
            target: "api::prefix".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Borrow,
                    ty: ValueType::String,
                }],
                result: Some(ValueType::BorrowedStringOption {
                    source_parameter: 0,
                }),
            },
        }],
    )
    .unwrap();
    assert_eq!(interface.format_version, FORMAT_VERSION);
    assert_eq!(
        value_storage_size(
            interface.exports[0].signature.result.as_ref().unwrap(),
            &[],
            &[]
        )
        .unwrap(),
        8
    );
    assert_eq!(
        PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
        interface
    );

    let mut legacy = interface.clone();
    legacy.format_version = 7;
    assert!(legacy
        .validate()
        .unwrap_err()
        .to_string()
        .contains("unsupported package interface version"));

    let mut invalid_source = interface.clone();
    if let Some(ValueType::BorrowedStringOption { source_parameter }) =
        invalid_source.exports[0].signature.result.as_mut()
    {
        *source_parameter = 1;
    }
    assert!(invalid_source.validate().is_err());
}

#[test]
fn nested_borrowed_string_results_have_depth_sized_storage() {
    let interface = PackageInterface::new(
        PackageIdentity {
            name: "borrowed_text".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "prefix".into(),
            target: "api::prefix".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Borrow,
                    ty: ValueType::String,
                }],
                result: Some(ValueType::BorrowedStringOptionChain {
                    source_parameter: 0,
                    depth: 2,
                }),
            },
        }],
    )
    .unwrap();
    assert_eq!(interface.format_version, FORMAT_VERSION);
    assert_eq!(
        value_storage_size(
            interface.exports[0].signature.result.as_ref().unwrap(),
            &[],
            &[]
        )
        .unwrap(),
        12
    );
    assert_eq!(
        PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
        interface
    );

    let mut legacy = interface.clone();
    legacy.format_version = 8;
    assert!(legacy
        .validate()
        .unwrap_err()
        .to_string()
        .contains("unsupported package interface version"));

    let mut excessive = interface;
    if let Some(ValueType::BorrowedStringOptionChain { depth, .. }) =
        excessive.exports[0].signature.result.as_mut()
    {
        *depth = 33;
    }
    assert!(excessive.validate().is_err());
}

#[test]
fn borrowed_string_record_results_validate_the_field_path() {
    let interface = PackageInterface::new_with_types(
        PackageIdentity {
            name: "borrowed_text".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "view".into(),
            target: "api::view".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Borrow,
                    ty: ValueType::String,
                }],
                result: Some(ValueType::BorrowedStringOptionRecord {
                    source_parameter: 0,
                    depth: 1,
                    module: "api".into(),
                    name: "Envelope".into(),
                    field_path: vec![0],
                }),
            },
        }],
        vec![PackageType {
            module: "api".into(),
            name: "Envelope".into(),
            size: 12,
            align: 4,
            fields: vec![
                RecordField {
                    name: "snippet".into(),
                    public: true,
                    offset: 0,
                    ty: ValueType::BorrowedStringOptionField { depth: 1 },
                },
                RecordField {
                    name: "length".into(),
                    public: true,
                    offset: 8,
                    ty: ValueType::U32,
                },
            ],
        }],
        vec![],
    )
    .unwrap();
    interface.validate().unwrap();
    assert_eq!(interface.format_version, FORMAT_VERSION);
    assert_eq!(
        PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
        interface
    );
    let mut old = interface.clone();
    old.format_version = 9;
    assert!(old
        .validate()
        .unwrap_err()
        .to_string()
        .contains("unsupported package interface version"));

    let mut invalid_path = interface.clone();
    if let Some(ValueType::BorrowedStringOptionRecord { field_path, .. }) =
        invalid_path.exports[0].signature.result.as_mut()
    {
        *field_path = vec![1];
    }
    assert!(invalid_path
        .validate()
        .unwrap_err()
        .to_string()
        .contains("field path or Option depth"));

    let mut invalid_depth = interface;
    if let Some(ValueType::BorrowedStringOptionRecord { depth, .. }) =
        invalid_depth.exports[0].signature.result.as_mut()
    {
        *depth = 2;
    }
    assert!(invalid_depth.validate().is_err());
}

#[test]
fn borrowed_string_option_rejects_sources_that_are_not_lent_strings() {
    let package = PackageIdentity {
        name: "borrowed_text".into(),
        version: None,
    };
    for source in [
        Parameter {
            access: ParameterAccess::Owned,
            ty: ValueType::String,
        },
        Parameter {
            access: ParameterAccess::Borrow,
            ty: ValueType::I32,
        },
    ] {
        let invalid = PackageInterface::new(
            package.clone(),
            vec![PackageExport {
                alias: "prefix".into(),
                target: "api::prefix".into(),
                signature: FunctionSignature {
                    parameters: vec![source],
                    result: Some(ValueType::BorrowedStringOption {
                        source_parameter: 0,
                    }),
                },
            }],
        );
        assert!(invalid.is_err());
    }
}

#[test]
fn interface_round_trips_and_is_byte_deterministic() {
    let first = sample().encode().unwrap();
    let second = sample().encode().unwrap();
    assert_eq!(first, second);
    assert_eq!(PackageInterface::decode(&first).unwrap(), sample());
}

#[test]
fn unit_parameters_round_trip_and_old_versions_fail() {
    let interface = PackageInterface::new(
        PackageIdentity {
            name: "unit_api".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "ignore".into(),
            target: "api::ignore".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::Unit,
                }],
                result: None,
            },
        }],
    )
    .unwrap();
    let encoded = interface.encode().unwrap();
    assert_eq!(PackageInterface::decode(&encoded).unwrap(), interface);

    let mut invalid_legacy = interface;
    invalid_legacy.format_version = 1;
    assert!(invalid_legacy
        .validate()
        .unwrap_err()
        .to_string()
        .contains("unsupported package interface version"));

    let borrowed_unit = PackageInterface::new(
        PackageIdentity {
            name: "unit_api".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "ignore".into(),
            target: "api::ignore".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Borrow,
                    ty: ValueType::Unit,
                }],
                result: None,
            },
        }],
    )
    .unwrap_err();
    assert!(borrowed_unit.to_string().contains("must be owned"));
}

#[test]
fn string_signatures_owned_parameters() {
    let mut interface = PackageInterface::new(
        PackageIdentity {
            name: "text_api".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "echo".into(),
            target: "api::echo".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::String,
                }],
                result: Some(ValueType::String),
            },
        }],
    )
    .unwrap();
    assert_eq!(interface.format_version, FORMAT_VERSION);
    assert_eq!(
        PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
        interface
    );

    let depth_sixteen = (0..15).fold(ValueType::U32, |inner, _| ValueType::List(Box::new(inner)));
    PackageInterface::new(
        interface.package.clone(),
        vec![PackageExport {
            alias: "deep".into(),
            target: "api::deep".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::List(Box::new(depth_sixteen)),
                }],
                result: None,
            },
        }],
    )
    .unwrap();

    interface.format_version = 2;
    assert!(interface
        .validate()
        .unwrap_err()
        .to_string()
        .contains("unsupported package interface version"));

    interface.format_version = FORMAT_VERSION;
    interface.exports[0].alias = PACKAGE_RESERVE_EXPORT.into();
    assert!(interface
        .validate()
        .unwrap_err()
        .to_string()
        .contains("reserved for package ABI adaptation"));
}

#[test]
fn recursive_list_signatures_valid_shapes() {
    let interface = PackageInterface::new(
        PackageIdentity {
            name: "collections".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "echo".into(),
            target: "api::echo".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::List(Box::new(ValueType::List(Box::new(ValueType::String)))),
                }],
                result: Some(ValueType::List(Box::new(ValueType::U32))),
            },
        }],
    )
    .unwrap();
    assert_eq!(interface.format_version, FORMAT_VERSION);
    assert_eq!(
        PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
        interface
    );

    let mut old = interface.clone();
    old.format_version = 3;
    assert!(old
        .validate()
        .unwrap_err()
        .to_string()
        .contains("unsupported package interface version"));

    let borrowed = PackageInterface::new(
        interface.package.clone(),
        vec![PackageExport {
            alias: "borrowed".into(),
            target: "api::borrowed".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Borrow,
                    ty: ValueType::List(Box::new(ValueType::U32)),
                }],
                result: None,
            },
        }],
    );
    assert_eq!(
        borrowed.unwrap().exports[0].signature.parameters[0].access,
        ParameterAccess::Borrow
    );

    let too_deep = (0..16).fold(ValueType::U32, |inner, _| ValueType::List(Box::new(inner)));
    let invalid = PackageInterface::new(
        interface.package.clone(),
        vec![PackageExport {
            alias: "too_deep".into(),
            target: "api::too_deep".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::List(Box::new(too_deep)),
                }],
                result: None,
            },
        }],
    );
    assert!(invalid
        .unwrap_err()
        .to_string()
        .contains("excessively nested"));

    let unit_list = PackageInterface::new(
        interface.package,
        vec![PackageExport {
            alias: "unit_list".into(),
            target: "api::unit_list".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::List(Box::new(ValueType::Unit)),
                }],
                result: None,
            },
        }],
    );
    assert!(unit_list.is_err());
}

#[test]
fn record_interfaces_validate_canonical_layouts_and_type_references() {
    let point = PackageType {
        module: "geometry".into(),
        name: "Point".into(),
        size: 8,
        align: 4,
        fields: vec![
            RecordField {
                name: "x".into(),
                public: true,
                offset: 0,
                ty: ValueType::I32,
            },
            RecordField {
                name: "y".into(),
                public: false,
                offset: 4,
                ty: ValueType::I16,
            },
        ],
    };
    let interface = PackageInterface::new_with_types(
        PackageIdentity {
            name: "geometry".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "translate".into(),
            target: "geometry::translate".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::Record {
                        module: "geometry".into(),
                        name: "Point".into(),
                    },
                }],
                result: Some(ValueType::List(Box::new(ValueType::Record {
                    module: "geometry".into(),
                    name: "Point".into(),
                }))),
            },
        }],
        vec![point.clone()],
        vec![PackageTypeExport {
            alias: "Point".into(),
            target: "geometry::Point".into(),
        }],
    )
    .unwrap();
    assert_eq!(interface.format_version, FORMAT_VERSION);
    assert_eq!(
        PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
        interface
    );

    let mut bad_offset = point.clone();
    bad_offset.fields[1].offset = 5;
    assert!(PackageInterface::new_with_types(
        interface.package.clone(),
        interface.exports.clone(),
        vec![bad_offset],
        interface.type_exports.clone(),
    )
    .unwrap_err()
    .to_string()
    .contains("noncanonical offset"));

    let mut by_value_recursive = point;
    by_value_recursive.fields[0].ty = ValueType::Record {
        module: "geometry".into(),
        name: "Point".into(),
    };
    assert!(PackageInterface::new_with_types(
        interface.package,
        Vec::new(),
        vec![by_value_recursive],
        Vec::new(),
    )
    .is_err());
}

#[test]
fn fixed_array_signatures_copy_canonical_inline_values() {
    let array = ValueType::Array {
        element: Box::new(ValueType::I32),
        length: 3,
    };
    let interface = PackageInterface::new(
        PackageIdentity {
            name: "arrays".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "roundtrip".into(),
            target: "api::roundtrip".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: array.clone(),
                }],
                result: Some(array.clone()),
            },
        }],
    )
    .unwrap();
    assert_eq!(interface.format_version, FORMAT_VERSION);
    assert_eq!(value_storage_size(&array, &[], &[]).unwrap(), 12);
    let mut legacy = interface.clone();
    legacy.format_version = 6;
    assert!(legacy
        .validate()
        .unwrap_err()
        .to_string()
        .contains("unsupported package interface version"));
    assert!(PackageInterface::new(
        interface.package.clone(),
        vec![PackageExport {
            alias: "empty".into(),
            target: "api::empty".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::Array {
                        element: Box::new(ValueType::I32),
                        length: 0,
                    },
                }],
                result: None,
            },
        }],
    )
    .is_err());

    let mut guest = Guest::new([vec![0; 256], vec![0; 256]]);
    guest.0[0][32..44].copy_from_slice(
        &[7i32, -2, 42]
            .into_iter()
            .flat_map(i32::to_le_bytes)
            .collect::<Vec<_>>(),
    );
    copy_owned_value_with_aggregates(&mut guest, 0, 32, 1, (), (), 96, &array, &[], &[]).unwrap();
    assert_eq!(&guest.0[1][96..108], &guest.0[0][32..44]);
    release_owned_value_with_aggregates(&mut guest, 1, 96, (), &array, &[], &[]).unwrap();
    assert_eq!(&guest.0[1][96..108], &[0; 12]);
}

#[test]
fn record_copy_and_cleanup_transfer_nested_string_ownership() {
    let record = PackageType {
        module: "api".into(),
        name: "Label".into(),
        size: 16,
        align: 4,
        fields: vec![
            RecordField {
                name: "id".into(),
                public: true,
                offset: 0,
                ty: ValueType::I32,
            },
            RecordField {
                name: "text".into(),
                public: true,
                offset: 4,
                ty: ValueType::String,
            },
        ],
    };
    let ty = ValueType::Record {
        module: "api".into(),
        name: "Label".into(),
    };
    let mut guest = Guest::new([vec![0; 1024], vec![0; 1024]]);
    guest.0[0][64..68].copy_from_slice(&42i32.to_le_bytes());
    guest.0[0][68..72].copy_from_slice(&24u32.to_le_bytes());
    guest.0[0][72..76].copy_from_slice(&3u32.to_le_bytes());
    guest.0[0][76..80].copy_from_slice(&16u32.to_le_bytes());
    guest.0[0][16..20].copy_from_slice(&3u32.to_le_bytes());
    guest.0[0][24..27].copy_from_slice(b"abc");

    copy_owned_value_with_types(
        &mut guest,
        0,
        64,
        1,
        (),
        (),
        128,
        &ty,
        std::slice::from_ref(&record),
    )
    .unwrap();
    assert_eq!(&guest.0[1][128..132], &42i32.to_le_bytes());
    let descriptor = &guest.0[1][132..144];
    let address = u32::from_le_bytes(descriptor[0..4].try_into().unwrap()) as usize;
    let allocation = u32::from_le_bytes(descriptor[8..12].try_into().unwrap()) as usize;
    assert_eq!(&guest.0[1][address..address + 3], b"abc");
    assert_ne!(allocation, 0);

    release_owned_value_with_types(&mut guest, 0, 64, (), &ty, std::slice::from_ref(&record))
        .unwrap();
    assert_eq!(&guest.0[0][64..80], &[0; 16]);
    release_owned_value_with_types(&mut guest, 1, 128, (), &ty, std::slice::from_ref(&record))
        .unwrap();
    assert_eq!(&guest.0[1][128..144], &[0; 16]);
}

#[test]
fn enum_interfaces_validate_variant_layouts_and_owned_string_payloads() {
    let enumeration = PackageEnum {
        module: "api".into(),
        name: "Message".into(),
        size: 16,
        align: 4,
        tag_size: 1,
        variants: vec![
            PackageEnumVariant {
                name: "Empty".into(),
                fields: Vec::new(),
            },
            PackageEnumVariant {
                name: "Text".into(),
                fields: vec![EnumField {
                    offset: 4,
                    ty: ValueType::String,
                }],
            },
        ],
    };
    let ty = ValueType::Enum {
        module: "api".into(),
        name: "Message".into(),
    };
    let interface = PackageInterface::new_with_aggregates(
        PackageIdentity {
            name: "messages".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "echo".into(),
            target: "api::echo".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ty.clone(),
                }],
                result: Some(ty),
            },
        }],
        Vec::new(),
        vec![enumeration.clone()],
        vec![PackageTypeExport {
            alias: "Message".into(),
            target: "api::Message".into(),
        }],
    )
    .unwrap();
    assert_eq!(interface.format_version, FORMAT_VERSION);
    assert_eq!(
        PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
        interface
    );

    let mut old = interface.clone();
    old.format_version = 5;
    assert!(old
        .validate()
        .unwrap_err()
        .to_string()
        .contains("unsupported package interface version"));

    let mut bad_layout = enumeration;
    bad_layout.variants[1].fields[0].offset = 1;
    assert!(PackageInterface::new_with_aggregates(
        interface.package.clone(),
        interface.exports,
        Vec::new(),
        vec![bad_layout],
        interface.type_exports,
    )
    .unwrap_err()
    .to_string()
    .contains("noncanonical payload offset"));
}

#[test]
fn enum_copy_and_cleanup_touch_only_the_active_variant_payload() {
    let enumeration = PackageEnum {
        module: "api".into(),
        name: "Message".into(),
        size: 16,
        align: 4,
        tag_size: 1,
        variants: vec![
            PackageEnumVariant {
                name: "Empty".into(),
                fields: Vec::new(),
            },
            PackageEnumVariant {
                name: "Text".into(),
                fields: vec![EnumField {
                    offset: 4,
                    ty: ValueType::String,
                }],
            },
        ],
    };
    let ty = ValueType::Enum {
        module: "api".into(),
        name: "Message".into(),
    };
    let mut guest = Guest::new([vec![0; 1024], vec![0; 1024]]);
    guest.0[0][64] = 1;
    guest.0[0][68..72].copy_from_slice(&24u32.to_le_bytes());
    guest.0[0][72..76].copy_from_slice(&3u32.to_le_bytes());
    guest.0[0][76..80].copy_from_slice(&16u32.to_le_bytes());
    guest.0[0][16..20].copy_from_slice(&3u32.to_le_bytes());
    guest.0[0][24..27].copy_from_slice(b"hey");
    let enums = std::slice::from_ref(&enumeration);

    // A malformed discriminant cannot grant access to the live-looking payload.
    guest.0[0][64] = 2;
    guest.0[1][128..144].fill(0xa5);
    let error =
        copy_owned_value_with_aggregates(&mut guest, 0, 64, 1, (), (), 128, &ty, &[], enums)
            .unwrap_err();
    assert!(error.contains("invalid variant tag"), "{error}");
    assert_eq!(&guest.0[1][128..144], &[0xa5; 16]);
    assert!(guest.1.released.is_empty());
    guest.0[0][64] = 1;
    copy_owned_value_with_aggregates(&mut guest, 0, 64, 1, (), (), 128, &ty, &[], enums).unwrap();
    assert_eq!(guest.0[1][128], 1);
    let copied_address = u32::from_le_bytes(guest.0[1][132..136].try_into().unwrap());
    assert_eq!(
        &guest.0[1][copied_address as usize..copied_address as usize + 3],
        b"hey"
    );

    release_owned_value_with_aggregates(&mut guest, 0, 64, (), &ty, &[], enums).unwrap();
    release_owned_value_with_aggregates(&mut guest, 1, 128, (), &ty, &[], enums).unwrap();
    assert_eq!(&guest.0[0][64..80], &[0; 16]);
    assert_eq!(&guest.0[1][128..144], &[0; 16]);
}

#[test]
fn string_signature_requires_validated_private_memory_hooks() {
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, Function, FunctionSection, Module, TypeSection,
        ValType,
    };

    let interface = PackageInterface::new(
        PackageIdentity {
            name: "text_api".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "echo".into(),
            target: "api::echo".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::String,
                }],
                result: Some(ValueType::String),
            },
        }],
    )
    .unwrap();
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32, ValType::I32], []);
    module.section(&types);
    let mut functions = FunctionSection::new();
    functions.function(0);
    module.section(&functions);
    let mut exports = ExportSection::new();
    exports.export("echo", ExportKind::Func, 0);
    module.section(&exports);
    let mut body = Function::new([]);
    body.instruction(&wasm_encoder::Instruction::End);
    let mut code = CodeSection::new();
    code.function(&body);
    module.section(&code);

    let module = module.finish();
    let mut wrong = interface.clone();
    wrong.exports[0].signature.parameters.clear();
    let mismatched = wrong.append_to_wasm(&module).unwrap();
    assert!(wrong
        .validate_wasm(&mismatched)
        .unwrap_err()
        .to_string()
        .contains("does not match its Wasm export"));
    let wasm = interface.append_to_wasm(&module).unwrap();
    assert!(interface
        .validate_wasm(&wasm)
        .unwrap_err()
        .to_string()
        .contains(PACKAGE_MEMORY_EXPORT));

    let borrowed = PackageInterface::new(
        PackageIdentity {
            name: "scalar_reference".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "next".into(),
            target: "api::next".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Borrow,
                    ty: ValueType::I64,
                }],
                result: Some(ValueType::I64),
            },
        }],
    )
    .unwrap();
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], [ValType::I64]);
    module.section(&types);
    let mut functions = FunctionSection::new();
    functions.function(0);
    module.section(&functions);
    let mut exports = ExportSection::new();
    exports.export("next", ExportKind::Func, 0);
    module.section(&exports);
    let mut body = Function::new([]);
    body.instruction(&wasm_encoder::Instruction::I64Const(1));
    body.instruction(&wasm_encoder::Instruction::End);
    let mut code = CodeSection::new();
    code.function(&body);
    module.section(&code);
    let wasm = borrowed.append_to_wasm(&module.finish()).unwrap();
    assert!(borrowed
        .validate_wasm(&wasm)
        .unwrap_err()
        .to_string()
        .contains(PACKAGE_MEMORY_EXPORT));
}

#[test]
fn wasm_section_round_trips_and_rejects_missing_or_duplicate_sections() {
    let wasm = b"\0asm\x01\0\0\0";
    let attached = sample().append_to_wasm(wasm).unwrap();
    assert_eq!(PackageInterface::from_wasm(&attached).unwrap(), sample());
    assert_eq!(
        PackageInterface::from_wasm(wasm),
        Err(Error::MissingSection)
    );
    let duplicate = append_custom_section(&attached, SECTION, &sample().encode().unwrap());
    assert_eq!(
        PackageInterface::from_wasm(&duplicate),
        Err(Error::DuplicateSection)
    );
}

#[test]
fn duplicate_aliases_and_unsorted_metadata_are_rejected() {
    let mut duplicate = sample();
    duplicate.exports.push(duplicate.exports[0].clone());
    assert!(duplicate.validate().is_err());
    let mut unsorted = sample();
    unsorted.exports.push(PackageExport {
        alias: "a".into(),
        target: "ops::a".into(),
        signature: FunctionSignature {
            parameters: Vec::new(),
            result: None,
        },
    });
    let bytes = serde_json::to_vec(&unsorted).unwrap();
    assert!(PackageInterface::decode(&bytes).is_err());
}

#[test]
fn invalid_manifest_paths_and_export_aliases_are_rejected() {
    let mut invalid_alias = sample();
    invalid_alias.exports[0].alias = "add now".into();
    assert!(invalid_alias.validate().is_err());

    let mut invalid_target = sample();
    invalid_target.exports[0].target = "ops::../add".into();
    assert!(invalid_target.validate().is_err());
}

#[test]
fn bundled_dependencies_round_trip_and_reject_duplicate_modules() {
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction, Module,
        TypeSection,
    };

    let interface = PackageInterface::new(
        PackageIdentity {
            name: "codec".into(),
            version: Some("1".into()),
        },
        vec![PackageExport {
            alias: "identity".into(),
            target: "api::identity".into(),
            signature: FunctionSignature {
                parameters: Vec::new(),
                result: None,
            },
        }],
    )
    .unwrap();
    let mut dependency = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], []);
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("identity", ExportKind::Func, 0);
    let mut function = Function::new([]);
    function.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&function);
    dependency
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let dependency = interface.append_to_wasm(&dependency.finish()).unwrap();
    let root = b"\0asm\x01\0\0\0";
    let forged = artifact::Header {
        package: PackageIdentity {
            name: "other".into(),
            version: None,
        },
        kind: artifact::Kind::Library,
        host: "cli".into(),
        entry: None,
        allocator: artifact::Allocator::Growable,
        stack_size: 4096,
        required: vec![],
        optional: vec![],
        dependencies: vec![],
        dependency_memory: Default::default(),
    }
    .append(&dependency)
    .unwrap();
    assert!(append_bundled_dependency(
        root,
        "memobits:package:codec@1",
        &["identity".into()],
        &forged
    )
    .unwrap_err()
    .to_string()
    .contains("header identity"));
    let bundled = append_bundled_dependency(
        root,
        "memobits:package:codec@1",
        &["identity".into()],
        &dependency,
    )
    .unwrap();
    assert_eq!(
        bundled_dependencies(&bundled).unwrap(),
        [BundledDependency {
            module: "memobits:package:codec@1".into(),
            exports: vec!["identity".into()],
            wasm: dependency.clone(),
        }]
    );
    let duplicated = append_custom_section(
        &bundled,
        BUNDLED_DEPENDENCY_SECTION,
        custom_sections(&bundled, BUNDLED_DEPENDENCY_SECTION).unwrap()[0],
    );
    assert!(bundled_dependencies(&duplicated).is_err());
}

#[test]
fn refused_string_copy_releases_partial_list_without_publishing_it() {
    let mut guest = Guest::new([vec![0; 128], vec![0; 128]]);
    let source = &mut guest.0[0];
    // A two-element list at 40 with its allocation header at 32.
    for (offset, value) in [
        (16, 40u32),
        (20, 2),
        (24, 32),
        (32, 24),
        (40, 80),
        (44, 4),
        (52, 84),
        (56, 4),
    ] {
        source[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    source[80..88].copy_from_slice(b"abcdefgh");
    let original = source.clone();
    let ty = ValueType::List(Box::new(ValueType::String));
    // Allow the list block and the first string, then refuse the second.
    guest.1.limit = Some(128 + 32 + 12);
    let error = copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ty).unwrap_err();
    assert_eq!(error, "mock allocation refused");
    assert_eq!(guest.1.released, [(1, 160), (1, 128)]);
    assert_eq!(guest.0[0], original);
    assert_eq!(&guest.0[1][16..28], &[0; 12]);
}

#[test]
fn failed_inline_copies_restore_fields_elements_and_variant_tags() {
    let pair = ValueType::Array {
        element: Box::new(ValueType::String),
        length: 2,
    };
    let record = PackageType {
        module: "api".into(),
        name: "Labels".into(),
        size: 28,
        align: 4,
        fields: vec![
            RecordField {
                name: "id".into(),
                public: true,
                offset: 0,
                ty: ValueType::U32,
            },
            RecordField {
                name: "names".into(),
                public: true,
                offset: 4,
                ty: pair.clone(),
            },
        ],
    };
    let labels = ValueType::Record {
        module: "api".into(),
        name: "Labels".into(),
    };
    let enumeration = PackageEnum {
        module: "api".into(),
        name: "Message".into(),
        size: 32,
        align: 4,
        tag_size: 1,
        variants: vec![
            PackageEnumVariant {
                name: "Empty".into(),
                fields: vec![],
            },
            PackageEnumVariant {
                name: "Data".into(),
                fields: vec![EnumField {
                    offset: 4,
                    ty: labels.clone(),
                }],
            },
        ],
    };
    let message = ValueType::Enum {
        module: "api".into(),
        name: "Message".into(),
    };
    // One layout, entered at three depths. The second string fails after
    // the first has allocated storage and the preceding fields were copied.
    for (ty, source) in [(pair, 24), (labels, 20), (message, 16)] {
        for invalid_utf8 in [false, true] {
            let mut guest = Guest::new([vec![0; 128], vec![0xa5; 128]]);
            for (offset, value) in [(16, 1u32), (20, 42), (24, 80), (28, 4), (36, 84), (40, 4)] {
                guest.0[0][offset..offset + 4].copy_from_slice(&value.to_le_bytes());
            }
            guest.0[0][80..88].copy_from_slice(b"abcdefgh");
            if invalid_utf8 {
                guest.0[0][84] = 0xff;
            } else {
                guest.1.limit = Some(140);
            }
            let original = guest.0[0].clone();
            let error = copy_owned_value_with_aggregates(
                &mut guest,
                0,
                source,
                1,
                (),
                (),
                48,
                &ty,
                std::slice::from_ref(&record),
                std::slice::from_ref(&enumeration),
            )
            .unwrap_err();
            assert_eq!(
                error,
                if invalid_utf8 {
                    "package String is not valid UTF-8"
                } else {
                    "mock allocation refused"
                }
            );
            assert_eq!(guest.1.released, [(1, 128)]);
            assert_eq!(guest.0[0], original);
            assert_eq!(&guest.0[1][..128], &[0xa5; 128], "{ty:?}");
        }
    }
}

#[test]
fn rollback_continues_after_a_release_error_and_preserves_the_copy_error() {
    let mut guest = Guest::new([vec![0; 128], vec![0x55; 128]]);
    for descriptor in [16, 28, 40] {
        guest.0[0][descriptor..descriptor + 4].copy_from_slice(&80u32.to_le_bytes());
        guest.0[0][descriptor + 4..descriptor + 8].copy_from_slice(&4u32.to_le_bytes());
    }
    let ty = ValueType::Array {
        element: Box::new(ValueType::String),
        length: 3,
    };
    guest.1.limit = Some(152);
    guest.1.fail_release = Some(140);
    let error = copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ty).unwrap_err();
    assert_eq!(
        error,
        "mock allocation refused; package copy rollback failed: mock release refused"
    );
    assert_eq!(guest.1.released, [(1, 140), (1, 128)]);
    assert_eq!(&guest.0[1][16..52], &[0x55; 36]);
}

#[test]
fn large_primitive_array_copy_uses_bounded_scratch() {
    let size = 1024 * 1024;
    let mut guest = Guest::new([(0..size).map(|i| (i % 251) as u8).collect(), vec![0; size]]);
    let ty = ValueType::Array {
        element: Box::new(ValueType::U32),
        length: (size / 4) as u32,
    };
    copy_owned_value(&mut guest, 0, 0, 1, (), (), 0, &ty).unwrap();
    assert_eq!(guest.0[0], guest.0[1]);
    assert_eq!((guest.1.reads, guest.1.writes), (0, 0));
    assert_eq!(guest.1.direct_accesses, 2 * (size / 8192));
}

#[test]
fn primitive_array_copy_handles_overlap_and_a_short_final_chunk() {
    let ty = ValueType::Array {
        element: Box::new(ValueType::U8),
        length: 16_387,
    };
    let initial: Vec<u8> = (0..16_400).map(|i| (i % 251) as u8).collect();
    for (source, target) in [(0, 5), (5, 0), (3, 3)] {
        let mut expected = initial.clone();
        expected.copy_within(source..source + 16_387, target);
        let mut guest = Guest::new([initial.clone(), vec![]]);
        copy_owned_value(&mut guest, 0, source as u32, 0, (), (), target as u32, &ty).unwrap();
        assert_eq!(guest.0[0], expected);
    }
}

#[test]
fn primitive_array_copy_checks_both_ranges_before_the_first_chunk() {
    let ty = ValueType::Array {
        element: Box::new(ValueType::U64),
        length: 2048,
    };
    for (source, target) in [(1, 0), (0, 1), (0, u32::MAX)] {
        let mut guest = Guest::new([vec![7; 16_384], vec![42; 16_384]]);
        assert!(copy_owned_value(&mut guest, 0, source, 1, (), (), target, &ty).is_err());
        assert_eq!(guest.1.direct_accesses, 0);
        assert!(guest.0[1].iter().all(|byte| *byte == 42));
    }
}

fn u32_list_guest(count: u32) -> Guest {
    let size = count * 4;
    let mut source = vec![0; 40 + size as usize];
    for (offset, value) in [(16, 40u32), (20, count), (24, 32), (32, size)] {
        source[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    for (index, byte) in source[40..].iter_mut().enumerate() {
        *byte = (index % 251) as u8;
    }
    Guest::new([source, vec![0; 128]])
}

#[test]
fn primitive_list_bulk_copy_preserves_contents_and_ownership() {
    let mut guest = u32_list_guest(262_144);
    // Spare capacity must not cross the package boundary.
    let live_end = guest.0[0].len();
    guest.0[0].extend_from_slice(&[0xa5; 64]);
    guest.0[0][32..36].copy_from_slice(&(1_048_576u32 + 64).to_le_bytes());
    let ty = ValueType::List(Box::new(ValueType::U32));
    let original = guest.0[0].clone();
    copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ty).unwrap();
    assert_eq!(&guest.0[1][136..], &original[40..live_end]);
    assert_eq!(
        (guest.1.reads, guest.1.writes, guest.1.direct_accesses),
        // Source descriptor and capacity, then the reserved target capacity.
        (4, 1, 256)
    );
    release_owned_value(&mut guest, 1, 16, (), &ty).unwrap();
    assert_eq!(guest.1.released, [(1, 128)]);
    assert_eq!(&guest.0[1][16..28], &[0; 12]);
    assert_eq!(guest.0[0], original);
}

#[test]
fn primitive_list_buffered_copy_rolls_back_on_a_late_write_failure() {
    let mut guest = u32_list_guest(4097);
    guest.1.buffered = true;
    guest.1.fail_write_number = Some(2);
    let original = guest.0[0].clone();
    let ty = ValueType::List(Box::new(ValueType::U32));
    let error = copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ty).unwrap_err();
    assert_eq!(error, "mock write refused");
    assert_eq!(guest.1.writes, 2);
    assert_eq!(guest.1.released, [(1, 128)]);
    assert_eq!(&guest.0[1][16..28], &[0; 12]);
    assert_eq!(guest.0[0], original);
    guest.1.fail_write_number = None;
    let start = guest.0[1].len() + 8;
    copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ty).unwrap();
    assert_eq!(&guest.0[1][start..], &original[40..]);
    assert_eq!(guest.1.direct_accesses, 0);
}

#[test]
fn primitive_list_refusal_never_publishes_or_releases_a_block() {
    let mut guest = u32_list_guest(4097);
    guest.1.limit = Some(128);
    let original = guest.0.clone();
    let ty = ValueType::List(Box::new(ValueType::U32));
    let error = copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ty).unwrap_err();
    assert_eq!(error, "mock allocation refused");
    assert_eq!(guest.0, original);
    assert!(guest.1.released.is_empty());
    assert_eq!(guest.1.direct_accesses, 0);
}

fn utf8_guest(bytes: &[u8], buffered: bool) -> Guest {
    let mut source = vec![0; 32];
    source[16..20].copy_from_slice(&32u32.to_le_bytes());
    source[20..24].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
    source.extend_from_slice(bytes);
    let mut guest = Guest::new([source, vec![0; 128]]);
    guest.1.buffered = buffered;
    guest
}

#[test]
fn large_utf8_transfer_bounds_temporary_io() {
    let bytes = "🌍".repeat(262_144);
    for buffered in [true, false] {
        let mut guest = utf8_guest(bytes.as_bytes(), buffered);
        copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ValueType::String).unwrap();
        assert_eq!(&guest.0[1][136..], bytes.as_bytes());
        assert_eq!(guest.1.largest_io, if buffered { 8192 } else { 12 });
    }
}

#[test]
fn utf8_transfer_preserves_every_multibyte_split() {
    for scalar in ["ş", "€", "🌍"] {
        for split in 1..scalar.len() {
            let text = format!("{}{scalar}son", "a".repeat(8192 - split));
            for buffered in [true, false] {
                let mut guest = utf8_guest(text.as_bytes(), buffered);
                copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ValueType::String).unwrap();
                assert_eq!(&guest.0[1][136..], text.as_bytes());
            }
        }
    }
}

#[test]
fn invalid_utf8_near_chunk_boundary_fails_before_reservation() {
    for suffix in [
        &[0xf0, 0x9f, 0x8c][..],
        &[0xf0, 0x9f, 0x41, 0x8d],
        &[0xff, 0x80],
    ] {
        let mut bytes = vec![b'a'; 8191];
        bytes.extend_from_slice(suffix);
        for buffered in [true, false] {
            let mut guest = utf8_guest(&bytes, buffered);
            guest.1.limit = Some(128);
            let error =
                copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ValueType::String).unwrap_err();
            assert_eq!(error, "package String is not valid UTF-8");
            assert_eq!(guest.0[1], [0; 128]);
            assert!(guest.1.released.is_empty());
        }
    }
}

#[test]
fn failed_utf8_chunk_write_releases_the_new_block() {
    let text = "ş".repeat(8193);
    let mut guest = utf8_guest(text.as_bytes(), true);
    guest.1.fail_write_number = Some(2);
    let error = copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ValueType::String).unwrap_err();
    assert_eq!(error, "mock write refused");
    assert_eq!(guest.1.released, [(1, 128)]);
    assert_eq!(&guest.0[1][16..28], &[0; 12]);
    assert_eq!(&guest.0[0][32..], text.as_bytes());
}

#[test]
fn scalar_interface_requires_current_version() {
    // Deliberately omit fields added for aggregates and type exports. Using
    // today's serializer to construct the input would hide reader regressions.
    let fixture = r#"{"format_version":1,"package":{"name":"math","version":"1.2.3"},"exports":[{"alias":"add","target":"ops::add","signature":{"parameters":[{"access":"owned","ty":"i32"},{"access":"borrow","ty":"u32"}],"result":"i64"}}]}"#;
    let current = fixture.replacen(":1,", &format!(":{FORMAT_VERSION},"), 1);
    assert_eq!(
        PackageInterface::decode(current.as_bytes()).unwrap(),
        sample()
    );
    for invalid in (0..FORMAT_VERSION).chain([FORMAT_VERSION + 1]) {
        let text = fixture.replacen(":1,", &format!(":{invalid},"), 1);
        assert!(PackageInterface::decode(text.as_bytes()).is_err());
    }
    for end in 0..fixture.len() {
        assert!(PackageInterface::decode(&fixture.as_bytes()[..end]).is_err());
    }
}

#[test]
fn malformed_nested_reservation_never_reaches_release() {
    // The list and its first string are valid and grow memory. Refuse only
    // the second string and retain the old destination descriptor.
    for block in [u32::MAX - 3, 172, 164, 0, 61, 64] {
        let mut guest = Guest::new([vec![0; 128], vec![0; 128]]);
        guest.0[1][16..28].fill(0x55);
        for (offset, value) in [
            (16, 40u32),
            (20, 2),
            (24, 32),
            (32, 24),
            (40, 80),
            (44, 4),
            (52, 84),
            (56, 4),
        ] {
            guest.0[0][offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        }
        guest.0[0][80..88].copy_from_slice(b"abcdefgh");
        guest.1.bad_reply = Some((172, block));
        let ty = ValueType::List(Box::new(ValueType::String));
        let result = copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ty);
        assert!(result.is_err(), "invalid block {block}");
        assert_eq!(guest.1.released, [(1, 160), (1, 128)], "block {block}");
        assert_eq!(&guest.0[1][16..28], &[0x55; 12]);
    }
}

#[test]
fn invalid_list_reservation_is_never_published_or_released() {
    for block in [0, 5, 64, 120, u32::MAX - 7] {
        let mut guest = u32_list_guest(1);
        guest.1.bad_reply = Some((128, block));
        let ty = ValueType::List(Box::new(ValueType::U32));
        assert!(copy_owned_value(&mut guest, 0, 16, 1, (), (), 16, &ty).is_err());
        assert!(guest.1.released.is_empty());
        assert_eq!(guest.0[1], vec![0; 128]);
    }
}

#[test]
fn reserved_payload_end_and_capacity_are_independent_bounds() {
    assert_eq!(validate_reserved_block(8, 16, 32).unwrap(), 16);
    assert_eq!(validate_reserved_block(24, 0, 32).unwrap(), 32);
    for (block, length) in [(0, 1), (1, 1), (8, 17), (u32::MAX - 3, 0), (8, u32::MAX)] {
        assert!(validate_reserved_block(block, length, 32).is_err());
    }
    assert!(validate_reserved_capacity(15, 16).is_err());
    validate_reserved_capacity(16, 16).unwrap();
}

#[test]
fn rejected_borrowed_views_leave_both_caller_cells_untouched() {
    for (tag, address, length, original, reason) in [
        (2, 80u32, 1u32, 90u32, "invalid borrowed String option tag"),
        (0, 79, 1, 90, "precedes its source"),
        (0, 96, 1, 90, "exceeds its source range"),
        (0, 89, 2, 90, "exceeds its source range"),
        (0, 81, 1, u32::MAX, "exceeds its source range"),
    ] {
        // Identical contents at 80 and 96 cannot substitute for source identity.
        let mut guest = Guest::new([vec![0; 128], vec![0; 128]]);
        for (offset, value) in [(16, 80), (20, 10), (32, address), (36, length), (52, 32)] {
            guest.0[0][offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        }
        guest.0[0][48] = tag;
        guest.0[1][16..20].copy_from_slice(&original.to_le_bytes());
        guest.0[1][20] = 10;
        guest.0[1][48..76].fill(0xab);
        let before = guest.0[1].clone();
        let error =
            rehome_borrowed_string_option(&mut guest, 0, 48, 32, 16, 1, 48, 64, 16).unwrap_err();
        assert!(error.contains(reason), "{error}");
        assert_eq!(guest.0[1], before);
        assert!(guest.1.released.is_empty());
    }
}

// Handwritten wire bytes. Do not derive this fixture from the encoder.
const BATCH_V12: &str = concat!(
    r#"{"format_version":12,"package":{"name":"batch","version":"1.0"},"exports":["#,
    r#"{"alias":"send","target":"api::send","signature":{"parameters":["#,
    r#"{"access":"owned","ty":{"record":{"module":"api","name":"Batch"}}}],"result":null}}],"#,
    r#""types":[{"module":"api","name":"Batch","size":16,"align":4,"fields":["#,
    r#"{"name":"id","public":true,"offset":0,"ty":"i32"},"#,
    r#"{"name":"data","public":true,"offset":4,"ty":{"list":"u8"}}]}],"#,
    r#""enums":[],"type_exports":[{"alias":"Batch","target":"api::Batch"}]}"#,
);

#[test]
fn frozen_v12_owned_record_interface() {
    let expected = PackageInterface::new_with_types(
        PackageIdentity {
            name: "batch".into(),
            version: Some("1.0".into()),
        },
        vec![PackageExport {
            alias: "send".into(),
            target: "api::send".into(),
            signature: FunctionSignature {
                parameters: vec![Parameter {
                    access: ParameterAccess::Owned,
                    ty: ValueType::Record {
                        module: "api".into(),
                        name: "Batch".into(),
                    },
                }],
                result: None,
            },
        }],
        vec![PackageType {
            module: "api".into(),
            name: "Batch".into(),
            size: 16,
            align: 4,
            fields: vec![
                RecordField {
                    name: "id".into(),
                    public: true,
                    offset: 0,
                    ty: ValueType::I32,
                },
                RecordField {
                    name: "data".into(),
                    public: true,
                    offset: 4,
                    ty: ValueType::List(Box::new(ValueType::U8)),
                },
            ],
        }],
        vec![PackageTypeExport {
            alias: "Batch".into(),
            target: "api::Batch".into(),
        }],
    )
    .unwrap();
    assert_eq!(
        PackageInterface::decode(BATCH_V12.as_bytes()).unwrap(),
        expected
    );
    assert_eq!(expected.encode().unwrap(), BATCH_V12.as_bytes());
    for end in 0..BATCH_V12.len() {
        assert!(
            PackageInterface::decode(&BATCH_V12.as_bytes()[..end]).is_err(),
            "prefix {end}"
        );
    }
    for (from, to) in [
        ("version\":12", "version\":11"),
        ("version\":12", "version\":13"),
        ("owned", "dispose"),
        ("offset\":4", "offset\":0"),
        ("size\":16", "size\":12"),
        ("align\":4", "align\":2"),
        ("api::Batch", "api::Missing"),
    ] {
        let invalid = BATCH_V12.replacen(from, to, 1);
        assert_ne!(invalid, BATCH_V12);
        assert!(
            PackageInterface::decode(invalid.as_bytes()).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn frozen_v12_record_release_validates_the_list_before_disposal() {
    let interface = PackageInterface::decode(BATCH_V12.as_bytes()).unwrap();
    let ty = &interface.exports[0].signature.parameters[0].ty;
    let mut guest = Guest::new([vec![0; 128], vec![]]);
    // Batch at 64, allocation at 16, two data bytes at 24.
    for (offset, word) in [(64, 7u32), (68, 24), (72, 2), (76, 16), (16, 2)] {
        guest.0[0][offset..offset + 4].copy_from_slice(&word.to_le_bytes());
    }
    guest.0[0][16] = 1;
    assert!(release_owned_value_with_types(&mut guest, 0, 64, (), ty, &interface.types).is_err());
    assert!(guest.1.released.is_empty());
    guest.0[0][16] = 2;
    release_owned_value_with_types(&mut guest, 0, 64, (), ty, &interface.types).unwrap();
    assert_eq!(guest.1.released, [(0, 16)]);
    assert_eq!(&guest.0[0][64..80], &[0; 16]);
    release_owned_value_with_types(&mut guest, 0, 64, (), ty, &interface.types).unwrap();
    assert_eq!(guest.1.released, [(0, 16)]);
}
