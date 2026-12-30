use bald_version_script::DynamicList;

#[test]
fn cpp_dynamic_lists_match_exact_and_wildcard_names() {
    for lld in [false, true] {
        let mut list = DynamicList::default();
        list.add_bytes_for(br#"{ extern "C++" { "f(int)"; "f(int)"; "a*(int)"; ns::*; main; }; plain; };"#, lld)
            .unwrap();
        for (name, expected) in [
            ("_Z1fi", true),
            ("_Z1fv", false),
            ("_ZN2ns1gEv", true),
            ("main", true),
            ("mains", false),
            ("plain", true),
            ("f(int)", true),
            // A quoted name is no wildcard.
            ("_Z2abi", false),
        ] {
            assert_eq!(list.matches(name.as_bytes(), false), expected, "{name} {lld}");
        }
    }
}

#[test]
fn many_cpp_dynamic_list_names_are_not_scanned() {
    let count = 200_000;
    let names: String = (0..count).map(|i| format!("\"f{i}(int)\";")).collect();
    let mut list = DynamicList::default();
    list.add_bytes_for(format!("{{ extern \"C++\" {{ {names} }}; }};").as_bytes(), false).unwrap();
    for i in 0..count {
        let name = format!("f{i}");
        assert!(list.matches(format!("_Z{}{name}i", name.len()).as_bytes(), false));
    }
    assert!(!list.matches(b"_Z1fi", false));
}

/// The names of GNU ld 2.44 and of LLD 18 to 23.
#[test]
fn cpp_dynamic_lists_match_names_with_versions() {
    for (pattern, lld, expected) in [
        ("\"f(int)\"", false, [false, false]),
        ("\"f(int)\"", true, [true, false]),
        ("\"f(int)@V\"", true, [false, true]),
        ("f*", false, [true, true]),
        ("f*", true, [false, true]),
        ("_Z1f*", true, [false, false]),
    ] {
        let mut list = DynamicList::default();
        list.add_bytes_for(format!("{{ extern \"C++\" {{ {pattern}; }}; }};").as_bytes(), lld).unwrap();
        let found = ["_Z1fi@@V", "_Z1fi@V"].map(|name| list.matches(name.as_bytes(), false));
        assert_eq!(found, expected, "{pattern} {lld}");
    }
}
