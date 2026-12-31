use bald_macho_tbd_syntax::properties::{as_json_with_policy, has_properties};

const LEGACY: &str = r#"--- !tapi-tbd-v3
archs: [ x86_64, arm64 ]
platform: macosx
install-name: '/usr/lib/libFixture.dylib'
current-version: 2.7.3
exports:
  - symbols: [ _both, '_π' ]
    re-exports: [ /shared ]
    allowable-clients: [ client ]
  - archs: [ x86_64 ]
    weak-def-symbols: [ _intel ]
    re-exports: [ /intel ]
...
"#;
const MULTI: &str = r#"--- !tapi-tbd
tbd-version: 4
targets: [ arm64-macos ]
install-name: &main /main
exports:
  - targets: [ arm64-macos ]
    symbols: [ _first ]
  - symbols: [ _all ]
reexported-libraries:
  - libraries: [ /other ]
...
--- !tapi-tbd
tbd-version: 4
targets: [ x86_64-macos ]
install-name: /other
exports:
  - symbols: [ _other ]
...
"#;
pub fn run() {
    let legacy = as_json_with_policy(LEGACY, None, |_, _, _| false).unwrap();
    let lib = &legacy["main_library"];
    assert!(lib["exported_symbols"][0].get("targets").is_none());
    assert!(lib["reexported_libraries"][0].get("targets").is_none());
    assert_eq!(lib["exported_symbols"][1]["targets"][0].as_str(), Some("x86_64"));
    assert_eq!(lib["reexported_libraries"][1]["targets"][0].as_str(), Some("x86_64"));
    println!("{}", legacy);

    assert!(has_properties(MULTI));
    let selected = as_json_with_policy(MULTI, Some("x86_64-macos"), |_, _, _| false).unwrap();
    assert_eq!(selected["main_library"]["target_info"][0]["target"].as_str(), Some("__excluded__"));
    assert!(selected["libraries"][0].get("target_info").is_none());
    println!("{}", selected);
    let relaxed =
        as_json_with_policy(MULTI, Some("x86_64-macos"), |n, name, t| n == 0 && name == "/main" && t == "arm64-macos")
            .unwrap();
    assert!(relaxed["main_library"].get("target_info").is_none());
    println!("{}", relaxed);
    for bad in
        ["", "install-name: /bad\ncurrent-version: 1.2.3.4\n", "exports: []\n", "install-name: /bad\nunknown: []\n"]
    {
        let err = as_json_with_policy(bad, None, |_, _, _| false).unwrap_err();
        println!("rejected [{}]", err);
    }
}
