//! Combined generic array type/const substitution and interface evidence forwarding.
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "memobits-generic-const-evidence-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        let fixture = Self(path);
        fixture.write(
            "project.toml",
            "[package]\nname='generic-const-evidence'\nentry='app::main'\n",
        );
        fixture
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap()
    }

    fn result(&self, source: &str) -> String {
        self.write("src/app.mb", source);
        let source_run = self.run(&["run"]);
        assert!(
            source_run.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&source_run.stderr)
        );

        let build = self.run(&["build"]);
        assert!(
            build.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&build.stderr)
        );
        let wasm_run = self.run(&["run", "target/memobits/app.wasm"]);
        assert!(
            wasm_run.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&wasm_run.stderr)
        );
        assert_eq!(source_run.stdout, wasm_run.stdout, "{source}");
        String::from_utf8(source_run.stdout)
            .unwrap()
            .trim()
            .to_owned()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn generic_array_type_const_and_evidence_forward_through_nested_specializations() {
    let f = Fixture::new();
    f.write(
        "src/common.mb",
        include_str!("fixtures/generic_const_evidence_cli/common.mb"),
    );
    f.write(
        "src/left.mb",
        include_str!("fixtures/generic_const_evidence_cli/left.mb"),
    );
    f.write(
        "src/right.mb",
        include_str!("fixtures/generic_const_evidence_cli/right.mb"),
    );
    assert_eq!(
        f.result(
            r#"
            use left;
            use right;
            fn main() -> i32 { left::run() + right::run() }
            "#
        ),
        "Result: i32(63)"
    );
}

#[test]
fn generic_compound_assign_evidence_forwards_to_owned_locals_and_array_places() {
    let f = Fixture::new();
    assert_eq!(
        f.result(include_str!(
            "fixtures/generic_const_evidence_cli/compound_assign.mb"
        )),
        "Result: i32(82)"
    );
}

#[test]
fn generic_array_compounds_forward_add_sub_mul_div_and_shr_evidence() {
    let f = Fixture::new();
    let families = [
        ("add", "AddAssign", "add_assign", "+=", 10, 5),
        ("sub", "SubAssign", "sub_assign", "-=", 10, 3),
        ("mul", "MulAssign", "mul_assign", "*=", 3, 4),
        ("div", "DivAssign", "div_assign", "/=", 81, 3),
        ("shr", "ShrAssign", "shr_assign", ">>=", 48, 2),
    ];
    let mut source = String::new();
    for (_, interface, _, _, _, _) in families {
        source.push_str(&format!("use core::ops::{interface};\n"));
    }
    for (name, interface, method, operator, _, _) in families {
        let type_name = format!("{}Cell", name.to_ascii_uppercase());
        let rhs_name = format!("{}Arg", name.to_ascii_uppercase());
        source.push_str(&format!(
            "type {type_name} {{ value: u32 }} type {rhs_name} {{ value: u32 }}\n"
        ));
        source.push_str(&format!(
            "extend {type_name} of {interface} {{ type Rhs = {rhs_name}; fn {method}(share self, rhs: {rhs_name}) {{ self.value {operator} rhs.value; }} }}\n"
        ));
        source.push_str(&format!(
            "fn apply_{name}<T, const N: u32>(var values: array<T, N>, index: u32, rhs: T::Rhs) -> array<T, N> where T: {interface} {{ values[index] {operator} rhs; values }}\n"
        ));
        source.push_str(&format!(
            "fn forward_{name}<T, const N: u32>(var values: array<T, N>, index: u32, rhs: T::Rhs) -> array<T, N> where T: {interface} {{ apply_{name}(values, index, rhs) }}\n"
        ));
    }
    source.push_str("fn main() -> i32 {\n");
    let mut terms = Vec::new();
    for (name, _, _, _, lhs, rhs) in families {
        let type_name = format!("{}Cell", name.to_ascii_uppercase());
        let rhs_name = format!("{}Arg", name.to_ascii_uppercase());
        source.push_str(&format!(
            "let {name} := forward_{name}([{type_name} {{ value: {lhs} }}], 0, {rhs_name} {{ value: {rhs} }});\n"
        ));
        terms.push(format!("{name}[0].value as i32"));
    }
    source.push_str(&format!("{}\n}}\n", terms.join(" + ")));

    assert_eq!(f.result(&source), "Result: i32(73)");
}

#[test]
fn generic_array_add_assign_captures_index_once_mutates_rhs_and_checks_loans() {
    let f = Fixture::new();
    let source = include_str!("fixtures/generic_const_evidence_cli/index_once.mb");
    assert_eq!(f.result(source), "Result: i32(42)");

    let disjoint = include_str!("fixtures/generic_const_evidence_cli/disjoint.mb");
    // The disjoint source element remains 5; the target becomes 10 + 5,
    // followed by the explicit +5 in main.
    assert_eq!(f.result(disjoint), "Result: i32(25)");

    let overlapping = include_str!("fixtures/generic_const_evidence_cli/overlap.mb");
    f.write("src/app.mb", overlapping);
    let output = f.run(&["run"]);
    assert!(!output.status.success(), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("BE005"), "{stderr}");
    assert!(stderr.contains("values[0]"), "{stderr}");
    assert!(stderr.contains("shared"), "{stderr}");
}

#[test]
fn generic_array_compound_rhs_early_return_skips_bounds_check_and_method() {
    let f = Fixture::new();
    let source = include_str!("fixtures/generic_const_evidence_cli/early_return.mb");
    assert_eq!(f.result(source), "Result: i32(41)");
}

const COMPOUND_FAMILIES: [(&str, &str, &str, &str, u32, u32, u32); 10] = [
    ("Add", "AddAssign", "add_assign", "+=", 12, 3, 15),
    ("Sub", "SubAssign", "sub_assign", "-=", 12, 3, 9),
    ("Mul", "MulAssign", "mul_assign", "*=", 12, 3, 36),
    ("Div", "DivAssign", "div_assign", "/=", 12, 3, 4),
    ("Rem", "RemAssign", "rem_assign", "%=", 12, 3, 0),
    ("And", "BitAndAssign", "bitand_assign", "&=", 12, 3, 0),
    ("Or", "BitOrAssign", "bitor_assign", "|=", 12, 3, 15),
    ("Xor", "BitXorAssign", "bitxor_assign", "^=", 12, 3, 15),
    ("Shl", "ShlAssign", "shl_assign", "<<=", 12, 3, 96),
    ("Shr", "ShrAssign", "shr_assign", ">>=", 12, 3, 1),
];

#[test]
fn generic_compound_families_allow_disjoint_projected_index_loans() {
    let f = Fixture::new();
    let mut source = String::new();
    for (_, interface, _, _, _, _, _) in COMPOUND_FAMILIES {
        source.push_str(&format!("use core::ops::{interface};\n"));
    }
    for (name, interface, method, operator, _, _, _) in COMPOUND_FAMILIES {
        let ty = format!("{name}Cell");
        let holder = format!("{name}Holder");
        source.push_str(&format!(
            "type {ty} {{ value: u32 }}\n\
             type {holder} {{ items: array<{ty}, 2> }}\n\
             extend {ty} of {interface} {{ type Rhs = {ty}; \
             fn {method}(share self, rhs: {ty}) {{ self.value {operator} rhs.value; }} }}\n\
             fn copy_{name}(value: borrow {ty}) -> {ty} {{ {ty} {{ value: value.value }} }}\n\
             fn update_{name}<T>(var holder: {holder}, witness: T) -> {holder} \
             where T: {interface} {{ \
                 holder.items[0] {operator} copy_{name}(holder.items[1].borrow()); \
                 holder \
             }}\n"
        ));
    }
    source.push_str("fn main() -> i32 {\n");
    let mut terms = Vec::new();
    for (name, _, _, _, lhs, rhs, _) in COMPOUND_FAMILIES {
        let ty = format!("{name}Cell");
        let holder = format!("{name}Holder");
        source.push_str(&format!(
            "let result_{name} := update_{name}({holder} {{ items: \
             [{ty} {{ value: {lhs} }}, {ty} {{ value: {rhs} }}] }}, \
             {ty} {{ value: 0 }});\n"
        ));
        terms.push(format!("result_{name}.items[0].value as i32"));
    }
    source.push_str(&format!("{}\n}}\n", terms.join(" + ")));
    let expected_total = COMPOUND_FAMILIES.iter().map(|family| family.6).sum::<u32>();
    assert_eq!(f.result(&source), format!("Result: i32({expected_total})"));
}

#[test]
fn generic_compound_families_order_index_before_rhs_and_skip_bounds_and_method_on_return() {
    let f = Fixture::new();
    let mut source = String::new();
    for (_, interface, _, _, _, _, _) in COMPOUND_FAMILIES {
        source.push_str(&format!("use core::ops::{interface};\n"));
    }
    for (name, interface, method, operator, _, _, _) in COMPOUND_FAMILIES {
        let ty = format!("{name}Cell");
        source.push_str(&format!(
            "type {ty} {{ value: u32 }}\n\
             extend {ty} of {interface} {{ type Rhs = {ty}; \
             fn {method}(share self, rhs: {ty}) {{ self.value += 1 / rhs.value; }} }}\n\
             fn early_{name}<T, const N: u32>(var values: array<T, N>, \
                 fallback: array<T, N>, alternative: array<T, N>, \
                 var index: u32) -> array<T, N> \
             where T: {interface} {{ \
                 values[{{ index += 1; index }}] {operator} {{ \
                     if index == 1 {{ return fallback; }} \
                     return alternative; \
                     {ty} {{ value: 0 }} \
                 }}; \
                 values \
             }}\n"
        ));
    }
    source.push_str("fn main() -> i32 {\n");
    let mut terms = Vec::new();
    for (name, _, _, _, _, _, _) in COMPOUND_FAMILIES {
        let ty = format!("{name}Cell");
        source.push_str(&format!(
            "let values_{name} := [{ty} {{ value: 42 }}];\n\
             let fallback_{name} := [{ty} {{ value: 41 }}];\n\
             let alternative_{name} := [{ty} {{ value: 40 }}];\n\
             let result_{name} := early_{name}(values_{name}, \
                 fallback_{name}, alternative_{name}, 0);\n"
        ));
        terms.push(format!("result_{name}[0].value as i32"));
    }
    source.push_str(&format!("{}\n}}\n", terms.join(" + ")));
    assert_eq!(f.result(&source), "Result: i32(410)");
}

#[test]
fn overloaded_sub_mul_div_rem_evaluate_operands_left_to_right_in_source_and_wasm() {
    let f = Fixture::new();
    let families = [
        ("Sub", "Sub", "sub", "-", 16),
        ("Mul", "Mul", "mul", "*", 80),
        ("Div", "Div", "div", "/", 5),
        ("Rem", "Rem", "rem", "%", 0),
    ];
    let mut source = String::new();
    for (_, interface, _, _, _) in families {
        source.push_str(&format!("use core::ops::{interface};\n"));
    }
    for (name, interface, method, operator, _) in families {
        source.push_str(&format!(
            "type {name}Left {{ value: i32 }} type {name}Right {{ value: i32 }} \
             type {name}Output {{ value: i32 }}\n\
             extend {name}Left of {interface} {{ type Rhs = {name}Right; \
             type Output = {name}Output; fn {method}(self, rhs: {name}Right) \
             -> {name}Output {{ {name}Output {{ value: self.value {operator} rhs.value }} }} }}\n"
        ));
    }
    source.push_str("fn main() -> i32 { var order: u32 = 0; var total: i32 = 0;\n");
    for (name, _, _, operator, _) in families {
        source.push_str(&format!(
            "order = 0; let result_{name} := \
             {{ order = order * 10 + 1; {name}Left {{ value: 20 }} }} {operator} \
             {{ if order % 10 != 1 {{ return 0; }} order = order * 10 + 2; \
                {name}Right {{ value: 4 }} }}; \
             if order % 100 != 12 {{ return 0; }} total += result_{name}.value;\n"
        ));
    }
    source.push_str("total\n}\n");
    let expected_total = families.iter().map(|family| family.4).sum::<i32>();
    assert_eq!(f.result(&source), format!("Result: i32({expected_total})"));
}

#[test]
fn overloaded_add_shift_and_bitand_equality_keep_operator_precedence() {
    let f = Fixture::new();
    assert_eq!(
        f.result(include_str!(
            "fixtures/generic_const_evidence_cli/precedence.mb"
        )),
        "Result: i32(42)"
    );
}

#[test]
fn short_circuit_skips_rhs_effects_in_source_and_wasm() {
    let f = Fixture::new();
    assert_eq!(
        f.result(include_str!(
            "fixtures/generic_const_evidence_cli/short_circuit.mb"
        )),
        "Result: i32(42)"
    );
}

#[test]
fn primitive_shifts_accept_signed_values_and_require_u32_counts() {
    let f = Fixture::new();
    for shift in ["<<", ">>"] {
        f.write(
            "src/app.mb",
            &format!(
                "fn main() -> i32 {{ let value: i32 = 1; let count: u32 = 1; value {shift} count }}"
            ),
        );
        let output = f.run(&["build"]);
        assert!(output.status.success(), "{shift}: {output:?}");
        f.write(
            "src/app.mb",
            &format!(
                "fn main() -> i32 {{ let value: i32 = 1; let count: i32 = 1; value {shift} count }}"
            ),
        );
        let output = f.run(&["build"]);
        assert!(!output.status.success(), "{shift}: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("TE002"), "{shift}: {stderr}");
        assert!(
            stderr.contains("expected u32, found i32"),
            "{shift}: {stderr}"
        );
    }
}

#[test]
fn assignment_and_short_circuit_operators_resist_user_overloads() {
    let f = Fixture::new();
    assert_eq!(
        f.result(include_str!(
            "fixtures/generic_const_evidence_cli/overloads.mb"
        )),
        "Result: i32(42)"
    );

    for (operator, interface, method) in [("&&", "BitAnd", "bitand"), ("||", "BitOr", "bitor")] {
        f.write(
            "src/app.mb",
            &format!(
                "use core::ops::{interface}; \
                 type Left {{}} type Right {{}} type Output {{ value: bool }} \
                 extend Left of {interface} {{ type Rhs = Right; type Output = Output; \
                     fn {method}(self, rhs: Right) -> Output {{ Output {{ value: true }} }} }} \
                 fn main() -> bool {{ Left {{}} {operator} Right {{}} }}"
            ),
        );
        let output = f.run(&["build"]);
        assert!(!output.status.success(), "{operator}: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("TE002"), "{operator}: {stderr}");
        assert!(stderr.contains("expected bool"), "{operator}: {stderr}");
        assert!(
            !stderr.contains(&format!("no visible {interface} implementation")),
            "{operator} selected an overload instead of enforcing builtin bool operands: {stderr}"
        );
    }
}
