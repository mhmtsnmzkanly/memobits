use super::{err, Fixture};

#[test]
fn char_and_u32_are_distinct_scalar_types() {
    let f = Fixture::new("memobits-cli");
    f.write("char-mismatch.mb", "fn main() -> bool { 'A' == 65 }");
    let message = err(f.run(&["analyze", "char-mismatch.mb"]), "TE002");
    assert!(message.contains("expected char"), "{message}");
}

#[test]
fn u8_to_u32_cast_and_method_run_from_source_and_standalone_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='u8-widening'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/numeric/u8_cast.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(510))\n");
    let build = f.run(&["build", "--core", "--output", "widen.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "widen.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn numeric_casts_reject_nonnumeric_types_and_to_u32_stays_u8_only() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='u8-widening-errors'\n[host.cli]\nentry='main::main'\n",
    );
    for (source, code, message) in [
        (
            "fn main() -> u32 { let bytes: array<u8, 1> = [42]; let value: u32 = bytes[0]; value }",
            "TE002",
            "expected u32, found u8",
        ),
        (
            "fn main() -> u32 { true as u32 }",
            "TE007",
            "integer or floating-point source and target",
        ),
        (
            "fn main() -> u32 { let value: u16 = 255; value.to_u32() }",
            "TE007",
            "requires a u8 value",
        ),
        (
            "fn main() -> u32 { let bytes: array<u8, 1> = [42]; bytes[0].to_u32(1) }",
            "TE007",
            "takes no arguments",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["build", "--core"]), code);
        assert!(diagnostic.contains(message), "{source}: {diagnostic}");
    }
}

#[test]
fn numeric_casts_participate_in_constant_checks() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='u8-widening-constants'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn main() -> u32 { let byte: u8 = 255; byte as u32 + 1 }",
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(256)\n");

    f.write(
        "src/main.mb",
        "fn main() -> i8 { let value: u32 = 255; value as i8 }",
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i8(-1)\n");

    f.write("src/main.mb", "fn main() -> i8 { 255 as u8 as i8 + 1 }");
    let static_cast = f.run(&["run"]);
    assert!(static_cast.status.success(), "{static_cast:?}");
    assert_eq!(static_cast.stdout, b"Result: i8(0)\n");
    let static_build = f.run(&["build", "--core", "--output", "constant-cast.wasm"]);
    assert!(static_build.status.success(), "{static_build:?}");
    let static_artifact = f.run(&["run", "constant-cast.wasm"]);
    assert_eq!(static_artifact.stdout, b"Result: i32(0)\n");

    f.write(
        "src/main.mb",
        "fn increment(value: i8) -> i8 { value + 1 } fn main() -> i8 { increment(-1) }",
    );
    let dynamic_cast = f.run(&["run"]);
    assert!(dynamic_cast.status.success(), "{dynamic_cast:?}");
    assert_eq!(dynamic_cast.stdout, static_cast.stdout);
    let dynamic_build = f.run(&["build", "--core", "--output", "dynamic-cast.wasm"]);
    assert!(dynamic_build.status.success(), "{dynamic_build:?}");
    let dynamic_artifact = f.run(&["run", "dynamic-cast.wasm"]);
    assert_eq!(dynamic_artifact.stdout, b"Result: i32(0)\n");

    f.write("src/main.mb", "fn main() -> i8 { 127 as i8 + 1 }");
    let overflow = err(f.run(&["build", "--core"]), "LE001");
    assert!(
        overflow.contains("integer overflow in statically known expression"),
        "{overflow}"
    );

    f.write(
        "src/main.mb",
        "fn increment(value: i8) -> i8 { value + 1 } fn main() -> i8 { increment(127) }",
    );
    let dynamic_overflow = err(f.run(&["run"]), "RE007");
    assert!(
        dynamic_overflow.contains("integer overflow in addition"),
        "{dynamic_overflow}"
    );
}

#[test]
fn numeric_cast_matrix_and_rust_boundaries_match_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='cast-matrix'\n[host.cli]\nentry='main::main'\n",
    );
    let types = [
        "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64",
    ];
    let boundaries: [(&str, &[&str]); 10] = [
        ("i8", &["-128", "-1", "0", "127"]),
        ("i16", &["-32768", "-1", "0", "32767"]),
        ("i32", &["-2147483647", "-1", "0", "2147483647"]),
        (
            "i64",
            &["-9223372036854775807", "-1", "0", "9223372036854775807"],
        ),
        ("u8", &["0", "1", "255"]),
        ("u16", &["0", "1", "65535"]),
        ("u32", &["0", "1", "4294967295"]),
        ("u64", &["0", "1", "18446744073709551615"]),
        ("f32", &["-3.4e38", "-1.9", "0.9", "1.9", "3.4e38"]),
        ("f64", &["-1e300", "-1.9", "0.9", "1.9", "1e300"]),
    ];
    let format_float = |value: f64| {
        if value.is_infinite() {
            if value.is_sign_negative() {
                "(-1.0 / 0.0)".to_owned()
            } else {
                "(1.0 / 0.0)".to_owned()
            }
        } else {
            format!("{value:?}")
        }
    };
    let mut source = String::new();
    let mut calls = String::new();
    let mut call_index = 0;
    for (from, values) in boundaries {
        let source_is_float = from.starts_with('f');
        for (sample_index, literal) in values.iter().enumerate() {
            let integer = (!source_is_float).then(|| literal.parse::<i128>().unwrap());
            let mut float = source_is_float.then(|| literal.parse::<f64>().unwrap());
            if from == "f32" {
                float = float.map(|value| (value as f32) as f64);
            }
            let function = format!("check_{from}_{sample_index}");
            source.push_str(&format!("fn {function}(value: {from}) -> bool {{\n"));
            for to in types {
                let expected = match to {
                    "i8" => integer
                        .map(|v| format!("{}", v as i8))
                        .or_else(|| float.map(|v| format!("{}", v as i8)))
                        .unwrap(),
                    "i16" => integer
                        .map(|v| format!("{}", v as i16))
                        .or_else(|| float.map(|v| format!("{}", v as i16)))
                        .unwrap(),
                    "i32" => integer
                        .map(|v| format!("{}", v as i32))
                        .or_else(|| float.map(|v| format!("{}", v as i32)))
                        .unwrap(),
                    "i64" => integer
                        .map(|v| format!("{}", v as i64))
                        .or_else(|| float.map(|v| format!("{}", v as i64)))
                        .unwrap(),
                    "u8" => integer
                        .map(|v| format!("{}", v as u8))
                        .or_else(|| float.map(|v| format!("{}", v as u8)))
                        .unwrap(),
                    "u16" => integer
                        .map(|v| format!("{}", v as u16))
                        .or_else(|| float.map(|v| format!("{}", v as u16)))
                        .unwrap(),
                    "u32" => integer
                        .map(|v| format!("{}", v as u32))
                        .or_else(|| float.map(|v| format!("{}", v as u32)))
                        .unwrap(),
                    "u64" => integer
                        .map(|v| format!("{}", v as u64))
                        .or_else(|| float.map(|v| format!("{}", v as u64)))
                        .unwrap(),
                    "f32" => integer
                        .map(|v| format_float(v as f32 as f64))
                        .or_else(|| float.map(|v| format_float(v as f32 as f64)))
                        .unwrap(),
                    "f64" => integer
                        .map(|v| format_float(v as f64))
                        .or_else(|| float.map(format_float))
                        .unwrap(),
                    _ => unreachable!(),
                };
                source.push_str(&format!("    value as {to} == {expected} &&\n"));
            }
            source.push_str("    true\n}\n");
            calls.push_str(&format!(
                "    if !{function}({literal}) {{ return Err(Error {{ code: {} }}); }}\n",
                call_index + 1
            ));
            call_index += 1;
        }
    }
    source.push_str("fn main() -> bool ! Error {\n");
    source.push_str(&calls);
    for ty in types {
        let one = if ty.starts_with('f') { "1.0" } else { "1" };
        source.push_str(&format!("    let source_{ty}: {ty} = {one};\n"));
    }
    for from in types {
        for to in types {
            let expected = if to.starts_with('f') { "1.0" } else { "1" };
            source.push_str(&format!("    if source_{from} as {to} != {expected} {{ return Err(Error {{ code: 1 }}); }}\n"));
        }
    }
    source.push_str(
        r#"
    let left: i32 = 4;
    let right: u32 = 5;
    let mixed_add: u32 = left as u32 + right;
    let mixed_mul: u32 = left as u32 * right;
    let byte: i8 = 255 as i8;
    let all_bits: u32 = 4294967295;
    let signed: i32 = all_bits as i32;
    let unsigned: u64 = (-1 as i32) as u64;
    let fraction: i32 = (-1.9) as i32;
    let nan: u32 = (0.0 / 0.0) as u32;
    let saturated: u64 = 1e300 as u64;
    let rounded: u64 = 16777217 as f32 as u64;
    let narrowed: f32 = 16777217 as f32;
    let positive_infinity: u64 = (1.0 / 0.0) as u64;
    let negative_infinity: u64 = (-1.0 / 0.0) as u64;
    let high_saturated: i8 = 1e300 as i8;
    let low_saturated: i8 = (-1e300) as i8;
    let float_overflow: f32 = 1e300 as f32;
    Ok(byte == -1 && signed == -1 && unsigned == 18446744073709551615
        && mixed_add == 9 && mixed_mul == 20
        && fraction == -1 && nan == 0 && saturated == 18446744073709551615
        && rounded == 16777216 && narrowed == 16777216.0
        && positive_infinity == 18446744073709551615 && negative_infinity == 0
        && high_saturated == 127 && low_saturated == -128
        && float_overflow == (1.0 / 0.0))
}
"#,
    );
    f.write("src/main.mb", &source);
    let run = f.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "casts.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "casts.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, run.stdout);
}

#[test]
fn u32_wrapping_add_and_mul_match_source_and_standalone_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='u32-wrapping'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/numeric/wrapping_arithmetic.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(0))\n");
    let build = f.run(&["build", "--core", "--output", "wrapping.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "wrapping.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);

    f.write("src/main.mb", "fn main() -> u32 { 4294967295 + 1 }");
    let static_overflow = err(f.run(&["build", "--core"]), "LE001");
    assert!(
        static_overflow.contains("integer overflow in statically known expression"),
        "{static_overflow}"
    );

    f.write(
        "src/main.mb",
        "fn add(left: u32, right: u32) -> u32 { left + right } fn main() -> u32 { add(4294967295, 1) }",
    );
    let dynamic_overflow = err(f.run(&["run"]), "RE007");
    assert!(
        dynamic_overflow.contains("integer overflow in addition"),
        "{dynamic_overflow}"
    );
}

#[test]
fn u32_wrapping_methods_reject_wrong_types_and_arity() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='u32-wrapping-errors'\n[host.cli]\nentry='main::main'\n",
    );
    for (source, code) in [
        (
            "fn main() -> u32 { let value: f64 = 1.0; value.wrapping_add(1); 0 }",
            "TE007",
        ),
        (
            "fn main() -> u32 { let value: u32 = 1; value.wrapping_mul(1, 2) }",
            "TE010",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["build", "--core"]), code);
        assert!(diagnostic.contains("wrapping"), "{diagnostic}");
    }
}

#[test]
fn u32_bitwise_and_shifts_match_source_and_standalone_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='u32-bit-ops'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/numeric/bitwise_shifts.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(42))\n");
    let build = f.run(&["build", "--core", "--output", "bits.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bits.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);

    for count in [32, 33] {
        f.write(
            "src/main.mb",
            format!("fn main() -> u32 {{ 1 << {count} }}"),
        );
        let static_shift = err(f.run(&["build", "--core"]), "LE003");
        assert!(
            static_shift.contains("shift count must be less than 32"),
            "{static_shift}"
        );

        f.write(
            "src/main.mb",
            format!("fn shift(value: u32, count: u32) -> u32 {{ value >> count }} fn main() -> u32 ! Error {{ Ok(shift(1, {count})) }}"),
        );
        let dynamic_shift = err(f.run(&["run"]), "RE007");
        assert!(
            dynamic_shift.contains("shift count must be less than the bit width"),
            "{dynamic_shift}"
        );
    }

    for (source, diagnostic_code, message) in [
        (
            "fn main() -> u32 { let value: f64 = 1.0; value.bit_and(1); 0 }",
            "TE007",
            "bit_and() requires an integer receiver",
        ),
        (
            "fn main() -> u32 { let value: u32 = 1; value.bit_xor(1, 2) }",
            "TE010",
            "bit_xor() expects 1 argument",
        ),
        (
            "fn main() -> u32 { let count: i32 = 1; let value: u32 = 1; value << count }",
            "TE002",
            "expected u32",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["build", "--core"]), diagnostic_code);
        assert!(diagnostic.contains(message), "{source}: {diagnostic}");
    }
}

#[test]
fn published_numeric_analysis_example_remains_valid() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "numeric.mb",
        include_str!("../../../../examples/analysis/numeric.mb"),
    );
    let output = f.run(&["analyze", "numeric.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
