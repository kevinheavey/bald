//! Scripts large enough for the parallel tokenizer, word classification and
//! sharded exact index answer as a small script does.
use bald_version_script::{ExportVersion, VersionScript};

const NAMES: usize = 120_000;

fn name(index: usize) -> String {
    format!("_RNvCs{index:08}_5crate{}name{index}", "x".repeat(index % 300))
}

/// `A` lists every name; `B` repeats every tenth and adds globs, a
/// backslash and its own names.
fn script() -> String {
    let mut text = String::from("A {\n  global:\n");
    for index in 0..NAMES {
        text.push_str(&format!("    {};\n", name(index)));
    }
    text.push_str("  local:\n    *;\n};\nB {\n  global:\n");
    for index in (0..NAMES).step_by(10) {
        text.push_str(&format!("    {};\n", name(index)));
    }
    text.push_str("    only_b_*;\n    tail\\\\;\n    b_exact;\n};\n");
    text
}

#[test]
fn large_scripts_keep_first_owners_and_patterns() {
    let text = script();
    for lld in [false, true] {
        let script = VersionScript::parse_with(&text, lld).unwrap();
        assert_eq!(script.nodes().len(), 2);
        for index in [0, 1, 9, 10, 4_321, NAMES - 1] {
            assert_eq!(script.classify(name(index).as_bytes()), Some(ExportVersion::Node(0)), "{index}");
            assert_eq!(script.first_exact_version(name(index).as_bytes()).map(|v| v.to_vec()), Some(b"A".to_vec()));
        }
        assert_eq!(script.classify(b"b_exact"), Some(ExportVersion::Node(1)));
        assert_eq!(script.classify(b"only_b_thing"), Some(ExportVersion::Node(1)));
        assert_eq!(script.classify(b"not_listed"), None);
        let globals: Vec<_> = script.exact_globals().collect();
        // Every A name, every tenth again in B, and B's two exact names.
        assert_eq!(globals.len(), NAMES + NAMES / 10 + 2);
        assert!(globals[..NAMES].iter().all(|&(_, version, first)| version.unwrap() == "A" && first));
        assert!(
            globals[NAMES..NAMES + NAMES / 10].iter().all(|&(_, version, first)| version.unwrap() == "B" && !first)
        );
        for (index, &(exact, _, _)) in globals[..NAMES].iter().enumerate() {
            assert_eq!(exact, name(index).as_bytes());
        }
    }
}

#[test]
fn large_scripts_report_the_errors_small_ones_do() {
    let mut text = script();
    text.push_str("C { global: bad(; };\n");
    let error = VersionScript::parse_with(&text, true).unwrap_err().to_string();
    let small = VersionScript::parse_with("C { global: bad(; };", true).unwrap_err().to_string();
    let line = text.lines().count();
    assert_eq!(error, small.replace(" at line 1", &format!(" at line {line}")));
}

/// Runs of exact names broken by globs, and a long `local:` run, keep their
/// order, scope and patterns.
#[test]
fn large_scripts_keep_short_runs_and_local_runs() {
    let mut text = String::from("A {\n  global:\n");
    for index in 0..NAMES {
        if index % 1_000 == 999 {
            text.push_str(&format!("    glob{index}_*;\n"));
        } else {
            text.push_str(&format!("    {};\n", name(index)));
        }
    }
    text.push_str("  local:\n");
    for index in 0..NAMES / 2 {
        text.push_str(&format!("    hidden{index};\n"));
    }
    text.push_str("};\nB { global: *; };\n");
    for lld in [false, true] {
        let script = VersionScript::parse_with(&text, lld).unwrap();
        assert_eq!(script.global_count(0), NAMES);
        assert_eq!(script.classify(name(998).as_bytes()), Some(ExportVersion::Node(0)));
        assert_eq!(script.classify(b"glob999_tail"), Some(ExportVersion::Node(0)));
        assert_eq!(script.classify(name(1_000).as_bytes()), Some(ExportVersion::Node(0)));
        assert_eq!(script.classify(b"hidden7"), None);
        assert_eq!(script.classify(format!("hidden{}", NAMES / 2 - 1).as_bytes()), None);
        assert_eq!(script.classify(b"other"), Some(ExportVersion::Node(1)));
        let exact: Vec<_> = script.exact_globals().map(|(name, _, _)| name.to_vec()).collect();
        let expected: Vec<_> =
            (0..NAMES).filter(|index| index % 1_000 != 999).map(|index| name(index).into_bytes()).collect();
        assert_eq!(exact, expected);
    }
}

/// A mapped script's names stay in the mapping; the parse is the one an
/// owned copy of the text gives.
#[test]
fn mapped_large_scripts_parse_as_owned_text_does() {
    let text = script();
    let path = std::env::temp_dir().join(format!("bald-large-script-{}.map", std::process::id()));
    std::fs::write(&path, &text).unwrap();
    for lld in [false, true] {
        let bytes = bald_script_bytes::ScriptText::read(&path).unwrap();
        assert!(matches!(bytes, bald_script_bytes::ScriptText::Mapped(_)));
        let mapped = VersionScript::check_syntax_owned(bytes, lld).unwrap().into_script(lld).unwrap();
        let owned = VersionScript::parse_with(&text, lld).unwrap();
        let names = |script: &VersionScript| -> Vec<_> {
            script
                .exact_globals()
                .map(|(name, version, first)| (name.to_vec(), version.map(|v| v.to_vec()), first))
                .collect()
        };
        assert_eq!(names(&mapped), names(&owned));
        for index in [0, 10, 77_777, NAMES - 1] {
            assert_eq!(mapped.classify(name(index).as_bytes()), owned.classify(name(index).as_bytes()));
        }
        assert_eq!(mapped.classify(b"only_b_x"), owned.classify(b"only_b_x"));
        assert_eq!(mapped.classify(b"elsewhere"), owned.classify(b"elsewhere"));
    }
    std::fs::remove_file(&path).unwrap();
}

/// Long scripts look version names up in an index; short ones are scanned.
#[test]
fn version_names_find_their_first_node_in_short_and_long_scripts() {
    for count in [1, 32, 33, 200] {
        let nodes: String = (0..count).map(|i| format!("V{i} {{ global: f{i}; }};\n")).collect();
        let script = VersionScript::parse(&nodes).unwrap();
        let shifted = script.clone().with_default_version("lib.so");
        for i in 0..count {
            let name = format!("V{i}");
            assert_eq!(script.node_named(name.as_bytes()), Some(i), "{count}");
            assert_eq!(shifted.node_named(name.as_bytes()), Some(i + 1), "{count}");
            assert!(shifted.declares(name.as_bytes()));
            let versioned = script.classify_versioned(b"other", name.as_bytes(), true);
            assert_eq!(versioned, Some(Some(ExportVersion::Node(i))), "{count}");
        }
        assert_eq!(script.node_named(b"V"), None);
        assert_eq!(shifted.node_named(b"lib.so"), Some(0));
        assert!(!shifted.declares(b"lib.so"));
        assert!(script.with_default_version("V0").declares(b"V0"));
    }
}
