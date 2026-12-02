use super::common::Fixture;
use std::fs;

/// Create a project with an explicit manifest and named source modules.
pub(crate) fn project_fixture(prefix: &str, manifest: &str, modules: &[(&str, &str)]) -> Fixture {
    let fixture = Fixture::new(prefix);
    fs::create_dir_all(fixture.0.join("src")).unwrap();
    fixture.write("project.toml", manifest);
    for (name, source) in modules {
        fixture.write(format!("src/{name}.mb"), source);
    }
    fixture
}
