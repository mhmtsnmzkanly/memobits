mod common;
use common::Fixture;
use std::fs;

#[test]
fn cached_publication_protects_companions_and_retires_generated_wit() {
    let f = Fixture::new("publication");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    let build = |core: bool| {
        let mut args = vec![
            "build",
            "--cache-dir",
            if core { "cache" } else { "component-cache" },
            "--output",
            "app.wasm",
        ];
        if core {
            args.push("--core");
        }
        f.run(&args)
    };
    let read = |name: &str| fs::read(f.0.join(name)).unwrap();
    assert!(build(true).status.success());
    let core = read("app.wasm");
    assert!(build(false).status.success());
    let old = read("app.wasm");
    let wit = read("app.wit");
    let json = read("app.json");
    for name in ["app.wit", "app.json"] {
        f.write(name, "user file");
        assert!(!build(true).status.success());
        assert_eq!(read(name), b"user file");
        assert_eq!(read("app.wasm"), old);
        f.write(name, if name == "app.wit" { &wit } else { &json });
    }
    let deps = memobits_runner::dependency_directory(&f.0.join("app.wasm"));
    fs::create_dir(&deps).unwrap();
    fs::write(deps.join("mine"), b"private").unwrap();
    assert!(!build(true).status.success());
    assert_eq!(fs::read(deps.join("mine")).unwrap(), b"private");
    assert_eq!(read("app.wasm"), old);
    assert_eq!(read("app.wit"), wit);
    assert_eq!(read("app.json"), json);
    fs::remove_dir_all(deps).unwrap();
    let hit = build(true);
    assert!(
        hit.status.success() && String::from_utf8_lossy(&hit.stderr).contains("Build cache hit"),
        "{hit:?}"
    );
    assert_eq!(read("app.wasm"), core);
    assert!(!f.0.join("app.wit").exists());
}
