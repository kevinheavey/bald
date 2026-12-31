use std::fs;

use super::super::{python, successful};
use super::{scan_tree, write_tree};

fn lines(sources: &[&str]) -> Vec<Vec<usize>> {
    let output = successful(
        python()
            .args([
                "-c",
                r#"import json, sys
from script_support import load_script
scan = load_script("check-path-attributes.py").path_attribute_lines
print(json.dumps([scan(source) for source in sys.argv[1:]]))"#,
            ])
            .args(sources),
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn finds_direct_multiline_and_conditional_path_attributes() {
    let sources = [
        "#! /* inner */ [r#cfg_attr(any(), r#path = \"other.rs\")]",
        "#[ /* nested /* comment */ */ r#path = \"other.rs\"] mod other;",
        "#[path = \"other.rs\"] mod other;",
        "# ! [path = \"other.rs\"]",
        "# /* nested /* comment */ */ [\npath\n= \"other.rs\"] mod other;",
        "#[r#path = r\"other.rs\"] mod other;",
        "#[cfg_attr(any(), path = \"other.rs\")] mod other;",
        "#[cfg_attr(any(), /* nested /* comment */ */path = \"other.rs\")]",
        "#[cfg_attr(any(), // next attribute\n\tpath = \"other.rs\")]",
        "#[cfg_attr(any(),\u{2003}r#path = \"other.rs\")]",
        "#[cfg_attr(all(), allow(dead_code), path = \"other.rs\")] mod other;",
        "#[cfg_attr(any(), cfg_attr(all(unix, not(test)), path = \"other.rs\"))]",
        "#[cfg_attr(\nany(),\npath = \"other.rs\",\n)] mod other;",
    ];
    let findings = lines(&sources);
    assert_eq!(findings.len(), sources.len());
    for (source, hits) in sources.into_iter().zip(findings) {
        assert_eq!(hits.len(), 1, "{source}");
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn ignores_comments_literals_predicates_and_unrelated_attributes() {
    let literal = r####"// #[path = "comment.rs"]
/* #[path = "outer.rs"] /* #[path = "inner.rs"] */ */
/// Documentation: #[path = "example.rs"]
#[doc = "#[path = \"example.rs\"]"]
const TEXT: &str = "escaped quote: \" #[path = \"example.rs\"]";
const RAW: &str = r###"#[path = "example.rs"]"###;
const BYTES: &[u8] = br##"#[path = "example.rs"]"##;
const C: &std::ffi::CStr = cr#"#[path = "example.rs"]"#;
const HASH: char = '#';
const QUOTE: char = '\'';
fn borrow<'a>(value: &'a str) -> &'a str { value }
"####;
    let predicates = r#"#[cfg(path = "custom-cfg-value")]
#[cfg_attr(path = "custom-cfg-value", allow(dead_code))]
#[some_tool::path = "value"]
fn ordinary() { let path = "file.rs"; }
"#;
    assert_eq!(lines(&[literal, predicates]), [Vec::<usize>::new(), Vec::new()]);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn reports_separate_lines_and_attributes_inside_macros() {
    let sources = [
        "\n#[path = \"a.rs\"] mod a;\n#[cfg_attr(any(),\npath = \"b.rs\")] mod b;",
        "macro_rules! module { () => { #[path = \"other.rs\"] mod other; } }",
    ];
    assert_eq!(lines(&sources), [vec![2, 4], vec![1]]);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn scans_tests_benches_and_fuzz_targets_but_excludes_builds_and_vendor() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let paths = [
        "crates/example/src/lib.rs",
        "crates/example/tests/check.rs",
        "crates/example/benches/check.rs",
        "fuzz/fuzz_targets/check.rs",
        "fuzz/target/generated.rs",
        "third-party/vendor/src/lib.rs",
    ];
    write_tree(root, &paths.map(|path| (path, "#[path = \"other.rs\"] mod other;\n")));
    let rejected = scan_tree("check-path-attributes.py", root);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    let report = String::from_utf8_lossy(&rejected.stdout);
    assert_eq!(report.matches(":1: forbidden #[path]").count(), 4, "{report}");
    assert!(!report.contains("generated.rs") && !report.contains("vendor"), "{report}");
    for name in &paths[..4] {
        fs::write(root.join(name), "mod other; // #[path = \"old.rs\"]\n").unwrap();
    }
    let accepted = scan_tree("check-path-attributes.py", root);
    assert!(accepted.status.success(), "{accepted:?}");
}
