use super::*;
use memobits_diagnostics::SourceId;

fn template(name: &str) -> GenericFunctionTemplate {
    GenericFunctionTemplate {
        module: "module".into(),
        name: name.into(),
        span: Span {
            source: SourceId(0),
            start: 0,
            end: 1,
        },
        generic_parameters: Vec::new(),
        bounds: Vec::new(),
        bound_interfaces: Vec::new(),
        parameters: Vec::new(),
        result: None,
    }
}

#[test]
fn generic_names_shadow_qualified_names_without_mutating_shared_context() {
    let mut names = GenericFunctions {
        qualified: Rc::new(HashMap::from([("name".into(), template("qualified"))])),
        ..GenericFunctions::default()
    };
    let original = names.clone();
    names.insert("name".into(), template("local"));
    assert_eq!(names.get("name").unwrap().name, "local");
    assert_eq!(original.get("name").unwrap().name, "qualified");
    assert!(Rc::ptr_eq(&names.qualified, &original.qualified));
    assert!(!names.contains_key("missing"));
}

#[test]
fn module_environments_keep_signature_updates_private() {
    let mut initial = checker();
    Rc::make_mut(&mut initial.functions).insert("f".into(), I32);
    let environment = ModuleEnvironment::from_checker(&initial);
    let mut specialization = checker();
    environment.install(&mut specialization);
    assert!(Rc::ptr_eq(&initial.functions, &specialization.functions));
    Rc::make_mut(&mut specialization.functions).insert("f".into(), BOOL);
    assert_eq!(initial.functions.get("f"), Some(&I32));
    assert_eq!(specialization.functions.get("f"), Some(&BOOL));
    environment.install(&mut specialization);
    assert_eq!(specialization.functions.get("f"), Some(&I32));
}
