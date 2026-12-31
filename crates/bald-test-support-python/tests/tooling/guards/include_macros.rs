use std::fs;

use super::super::{python, run, successful};
use super::{scan_tree, write_tree};

fn lines(sources: &[&str]) -> Vec<Vec<usize>> {
    let output = successful(
        python()
            .args([
                "-c",
                r#"import json, sys
from script_support import load_script
scan = load_script("check-include-macros.py").include_lines
print(json.dumps([scan(source) for source in sys.argv[1:]]))"#,
            ])
            .args(sources),
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn finds_items_expressions_paths_and_other_delimiters() {
    assert_eq!(lines(&[r#"r#include /* separated */ !("other.rs");"#]), [vec![1]]);
    let sources = [
        "include!(\"shared.rs\");",
        "fn f() -> u32 { let x = include!(\"x.rs\"); x }",
        "core::include!(\"a.rs\");\n::std::include!(\"b.rs\");",
        "include![\"a.rs\"]; include ! { \"b.rs\" }",
        "include!(/* \"OUT_DIR\" */ \"a.rs\");",
        "include!(concat!(env!(\"OTHER_DIR\"), \"/a.rs\"));",
        "include!(concat!(\"../\", env!(\"OUT_DIR\")));",
        "macro_rules! m { () => { include!(\"a.rs\") } }",
    ];
    assert_eq!(lines(&sources), [vec![1], vec![1], vec![1, 2], vec![1, 1], vec![1], vec![1], vec![1], vec![1]]);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn allows_out_dir_and_ignores_comments_literals_and_other_macros() {
    let source = r####"include!(concat!(env!("OUT_DIR"), "/generated.rs"));
include!( concat!( env!( "OUT_DIR" ) , "/spaced.rs" ) );
// include!("comment.rs");
/* include!("outer.rs") /* include!("inner.rs") */ */
/// Documentation: include!("example.rs")
const TEXT: &str = "include!(\"string.rs\")";
const RAW: &str = r#"include!("raw.rs")"#;
const DATA: &str = include_str!("data.txt");
const BYTES: &[u8] = include_bytes!("data.bin");
macro_rules! include { () => {} }
fn include() {}
"####;
    assert_eq!(lines(&[source]), [Vec::<usize>::new()]);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn baseline_caps_each_file_and_only_shrinks() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let two = "include!(\"a.rs\");\ninclude!(\"b.rs\");\n";
    write_tree(
        root,
        &[
            ("crates/example/src/lib.rs", two),
            ("verification/probe.rs", "include!(\"a.rs\");\n"),
            ("crates/example/target/generated.rs", two),
            ("scripts/include-macro-baseline.txt", "# header\n2 crates/example/src/lib.rs\n"),
        ],
    );
    let rejected = scan_tree("check-include-macros.py", root);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    let report = String::from_utf8_lossy(&rejected.stdout);
    assert!(report.contains("verification/probe.rs: 1 include! (baseline 0) at lines 1"), "{report}");
    assert!(!report.contains("lib.rs") && !report.contains("generated.rs"), "{report}");

    fs::write(root.join("verification/probe.rs"), "mod a;\n").unwrap();
    fs::write(root.join("crates/example/src/lib.rs"), "include!(\"a.rs\");\n").unwrap();
    let stale = scan_tree("check-include-macros.py", root);
    assert_eq!(stale.status.code(), Some(1), "{stale:?}");
    assert!(String::from_utf8_lossy(&stale.stdout).contains("--update"), "{stale:?}");

    let update = |root: &std::path::Path| {
        run(python()
            .args([
                "-c",
                r#"import sys
from pathlib import Path
from script_support import load_script
sys.exit(load_script("check-include-macros.py").main(Path(sys.argv[1]), update=True))"#,
            ])
            .arg(root))
    };
    assert!(update(root).status.success());
    let baseline = fs::read_to_string(root.join("scripts/include-macro-baseline.txt")).unwrap();
    assert!(baseline.ends_with("\n1 crates/example/src/lib.rs\n"), "{baseline}");
    assert!(scan_tree("check-include-macros.py", root).status.success());

    // --update refuses to record a new use.
    fs::write(root.join("crates/example/src/lib.rs"), two).unwrap();
    assert_eq!(update(root).status.code(), Some(1));
    let unchanged = fs::read_to_string(root.join("scripts/include-macro-baseline.txt")).unwrap();
    assert_eq!(unchanged, baseline);
}
