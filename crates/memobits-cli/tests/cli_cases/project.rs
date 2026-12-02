use super::{err, Fixture};
use std::path::PathBuf;

#[test]
fn inventory_is_sorted_and_does_not_compile_sources() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='demo'\nversion='1.2'\nentry='main::run'\n[export]\nZed='z::Zed'\nAlpha='a::Alpha'\n");
    f.write("src/z.mb", "not valid source syntax");
    f.write("src/a/b.mb", "");
    f.write("src/ignored.txt", "");
    let output = f.run(&["project"]);
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("Package: demo\nVersion: 1.2\nEntry: main::run\n"));
    assert!(text.contains("Exports (2):\n  Alpha -> a::Alpha\n  Zed -> z::Zed\n"));
    assert!(text.contains(&format!(
        "Modules (2):\n  a::b -> {}\n  z -> z.mb\n",
        PathBuf::from("a").join("b.mb").display()
    )));
    assert_eq!(text.as_bytes(), f.run(&["project"]).stdout);
}

#[test]
fn override_uses_manifest_parent_for_sources() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "nested/custom.toml",
        "[package]\nname='override'\nentry='main::run'\nsrc='code'\n",
    );
    f.write("nested/code/main.mb", "");
    let output = f.run(&["project", "--project", "nested/custom.toml"]);
    assert!(output.status.success());
    assert!(String::from_utf8(output.stdout)
        .unwrap()
        .contains("Modules (1):\n  main -> main.mb\n"));
    let path = f.0.join("nested/custom.toml");
    assert!(f
        .run(&["project", "--project", path.to_str().unwrap()])
        .status
        .success());
}

#[test]
fn typed_project_failures_have_stable_codes() {
    let f = Fixture::new("memobits-cli");
    err(f.run(&["project"]), "PE001");
    f.write("project.toml", "this is not TOML");
    err(f.run(&["project"]), "PE002");
    f.write("project.toml", "[package]\nname=''\nentry='main::run'\n");
    err(f.run(&["project"]), "PE003");
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::run'\n",
    );
    err(f.run(&["project"]), "PE001");
    f.write("src/not-valid.mb", "");
    err(f.run(&["project"]), "PE003");
}

#[test]
fn cli_host_profile_is_validated_before_import_free_execution() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='host-profile'\nentry='main::main'\n\n[host]\nprofile = \"cli\"\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    let project = f.run(&["project"]);
    assert!(project.status.success(), "{project:?}");
    assert!(String::from_utf8_lossy(&project.stdout).contains("Host profile: cli (import-free)"));
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");

    for (manifest, code, expected) in [
        (
            "[package]\nname='missing-profile'\nentry='main::main'\n[host]\n",
            "PE003",
            "host.profile is required",
        ),
        (
            "[package]\nname='unknown-profile'\nentry='main::main'\n[host]\nprofile = \"browser\"\n",
            "PE003",
            "unknown host profile",
        ),
        (
            "[package]\nname='host-capability'\nentry='main::main'\n[host]\nprofile = \"cli\"\ncapability = \"clock\"\n",
            "PE002",
            "invalid project manifest",
        ),
        (
            "[package]\nname='host-import'\nentry='main::main'\n[host]\nprofile = \"cli\"\n[host.imports]\nclock = \"clock.now\"\n",
            "PE002",
            "invalid project manifest",
        ),
    ] {
        f.write("project.toml", manifest);
        let output = err(f.run(&["run"]), code);
        assert!(output.contains(expected), "{output}");
    }
}

#[test]
fn project_inventory_labels_configured_host_imports() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='host-profile'\nentry='main::main'\n[host]\nprofile='cli'\n[[host.imports]]\nmodule='memobits:console'\nname='write_i32'\nparams=['i32']\nresult='unit'\n");
    f.write("src/main.mb", "this is not valid Memobits source");
    let output = f.run(&["project"]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        stdout.lines().any(|line| line == "Host profile: cli"),
        "{stdout}"
    );
    assert!(
        stdout.contains("  import memobits:console.write_i32"),
        "{stdout}"
    );
}
