//! Verify the public contract with and without the optional Wasm backend.
use memobits_core::{CoreRegistry, Fold, IntKind, Method, Output, Scalar};

#[test]
fn every_inline_signature_agrees_with_folding_and_emission() {
    for &(name, method) in CoreRegistry::METHODS {
        let Method::Inline(operation) = method else {
            continue;
        };
        let signature = method.signature();
        assert_eq!(operation.arity(), signature.arity());
        for bits in [8, 16, 32, 64] {
            for signed in [false, true] {
                let kind = IntKind { bits, signed };
                let argument = signature.parameter.map(|ty| match ty {
                    Scalar::U32 => u32::MAX.into(),
                    Scalar::Receiver => kind.max(),
                });
                for value in [kind.min(), 0, 1, kind.max()] {
                    let Fold::Integer(result) = method.fold(kind, value, argument) else {
                        panic!("{name} failed to fold for {kind:?} at {value}");
                    };
                    match signature.result {
                        Output::Scalar(Scalar::U32) => {
                            assert!((0..=i128::from(bits)).contains(&result))
                        }
                        Output::Scalar(Scalar::Receiver) => assert!(kind.contains(result)),
                        _ => panic!("unexpected inline result for {name}"),
                    }
                }
                #[cfg(feature = "wasm-encoder")]
                {
                    use memobits_core::EmitContext;
                    let mut body = wasm_encoder::Function::new([]);
                    let mut emit = |argument| {
                        operation.emit(EmitContext {
                            body: &mut body,
                            kind,
                            receiver: 0,
                            argument,
                        })
                    };
                    let valid = signature.parameter.map(|_| 1);
                    let invalid = if valid.is_some() { None } else { Some(1) };
                    assert!(emit(invalid).is_err(), "{name} accepted incorrect arity");
                    assert!(emit(valid).is_ok(), "{name} rejected its own signature");
                }
            }
        }
    }
}

#[test]
fn folding_checks_the_receiver_and_shift_types() {
    let byte = IntKind::from_name("u8").unwrap();
    let rotate = CoreRegistry::resolve("rotate_left").unwrap();
    assert_eq!(rotate.fold(byte, 128, Some(1)), Fold::Integer(1));
    assert_eq!(rotate.fold(byte, 256, Some(1)), Fold::Unknown);
    assert_eq!(rotate.fold(byte, 1, Some(-1)), Fold::Unknown);
    assert_eq!(rotate.fold(byte, 1, Some(1i128 << 32)), Fold::Unknown);
    let abs = CoreRegistry::resolve("abs").unwrap();
    assert_eq!(abs.fold(byte, 1, None), Fold::Unknown);
    let signed = IntKind::from_name("i8").unwrap();
    assert_eq!(abs.fold(signed, -128, None), Fold::Overflow);
}

#[test]
fn string_calls_preserve_arity_argument_kind_and_allocation_policy() {
    use memobits_core::string::StringMethod::*;
    for (name, op, arity, string_arg, alloc) in [
        ("len", Len, 0, false, false),
        ("is_char_boundary", Boundary, 1, false, false),
        ("byte_at", ByteAt, 1, false, false),
        ("scalar_at", ScalarAt, 1, false, false),
        ("next_scalar", NextScalar, 1, false, false),
        ("slice", Slice, 2, false, true),
        ("concat", Concat, 1, true, true),
        ("starts_with", StartsWith, 1, true, false),
        ("ends_with", EndsWith, 1, true, false),
        ("find", Find, 1, true, false),
        ("split_next", SplitNext, 2, true, false),
        ("view", View, 2, false, false),
    ] {
        assert_eq!(memobits_core::string::StringMethod::resolve(name), Some(op));
        assert_eq!(op.arity(), arity, "{name}");
        assert_eq!(op.accepts_string(), string_arg, "{name}");
        assert_eq!(op.requires_alloc(), alloc, "{name}");
    }
    assert_eq!(memobits_core::string::StringMethod::resolve("get"), None);
}

#[cfg(feature = "wasm-encoder")]
#[test]
fn literals_store_utf8_byte_length_and_no_owner() {
    use memobits_core::string_descriptor::{encode, ALIGN, SIZE};
    assert_eq!((SIZE, ALIGN), (12, 4));
    assert_eq!(
        encode(0x1234, "aé🦀".len() as u32),
        [0x34, 0x12, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]
    );
}
