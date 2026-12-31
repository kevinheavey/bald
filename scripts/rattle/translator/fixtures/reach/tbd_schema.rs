//! Validate the actual Mach-O text stub schema, including the lookups
//! passed through ensure! in the ABI and umbrella checks.
use bald_macho_tbd_json_schema::{install_name, validate, validate_library_for_arch, version};
use serde_json::Value;

const DOCUMENT: &str = r#"{
    "main_library": {
        "install_names": [{"name":"/main"},{"name":"/ignored"}],
        "target_info": [
            {"target":"x86_64-macos","min_deployment":"12.3.4"},
            {"target":"arm64-macos","min_deployment":"12.0"}
        ],
        "swift_abi": [{"abi":7.0}],
        "parent_umbrellas": [{"umbrella":"Kit"}],
        "current_versions": [{"version":"2.7.3"}],
        "flags": [{"attributes":["flat_namespace"]}],
        "exported_symbols": [{"text":{"global":["_first","_π"]}}]
    }
}"#;

fn document() -> Value {
    serde_json::from_str(DOCUMENT).unwrap()
}

fn invalid(root: &Value, expected: &str) {
    let error = validate(root).unwrap_err().to_string();
    assert_eq!(error, expected);
    println!("{}", error);
}

pub fn run() {
    let mut root = document();
    validate(&root).unwrap();
    let library = &root["main_library"];
    assert_eq!(install_name(library), Some("/main"));
    assert_eq!(version(library, "current_versions").unwrap(), Some(0x020703));
    assert_eq!(version(library, "compatibility_versions").unwrap(), None);
    assert!(validate_library_for_arch(library, Some("x86_64-macos")).unwrap());
    assert!(!validate_library_for_arch(library, Some("i386-macos")).unwrap());
    root["main_library"]["swift_abi"][0]["abi"] = serde_json::json!(7.5);
    invalid(&root, "invalid abi section");
    root["main_library"]["swift_abi"][0] = serde_json::json!({});
    invalid(&root, "invalid abi section");
    root["main_library"]["swift_abi"][0]["abi"] = serde_json::json!(1);
    root["main_library"]["parent_umbrellas"][0]["umbrella"] = Value::Null;
    invalid(&root, "invalid umbrella section");
    let mut root = document();
    root["main_library"]["parent_umbrellas"][0] = serde_json::json!({});
    invalid(&root, "invalid umbrella section");
    let mut root = document();
    root["main_library"]["current_versions"][0]["version"] = serde_json::json!("2.256");
    // The architecture selector deliberately defers version parsing.
    assert!(validate_library_for_arch(&root["main_library"], Some("x86_64-macos")).unwrap());
    invalid(&root, "invalid current_versions version \"2.256\"");
    let mut root = document();
    root["main_library"]["target_info"][1]["min_deployment"] = serde_json::json!("12..3");
    let error = validate_library_for_arch(&root["main_library"], Some("x86_64-macos")).unwrap_err();
    assert_eq!(error.to_string(), "invalid min_deployment section");
    invalid(&root, "invalid min_deployment section");
    let mut root = document();
    root["main_library"]["exported_symbols"][0]["text"]["global"][1] = Value::Null;
    invalid(&root, "invalid global section");
}
