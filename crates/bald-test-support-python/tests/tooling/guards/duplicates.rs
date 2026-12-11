use std::collections::BTreeSet;
use std::fs;

use serde_json::Value;

use super::super::{python, successful};
use super::write_tree;

const RUST: &str = r#"fn summarize(values: &[u32], seed: u32) -> u32 {
    let mut total = seed;
    let mut previous = seed.rotate_left(3);
    for value in values {
        let next = value.wrapping_add(previous);
        if next > total {
            total = total.wrapping_add(next);
        } else {
            total = total.wrapping_sub(next);
        }
        previous = next.rotate_right(7);
        total ^= previous;
    }
    if total == seed {
        total = total.wrapping_add(19);
    }
    total.rotate_left(11)
}
"#;

const PYTHON: &str = r#"def summarize(values, seed):
    total = seed
    previous = seed * 3
    for value in values:
        next_value = value + previous
        if next_value > total:
            total += next_value
        else:
            total -= next_value
        previous = next_value * 7
        total ^= previous
    if total == seed:
        total += 19
    for value in reversed(values):
        previous = total + value
        if previous > seed:
            total ^= previous
        elif previous == seed:
            total += previous
        else:
            total -= previous
    return total * 11
"#;

fn paths(report: &Value, filter: impl Fn(&Value) -> bool) -> BTreeSet<&str> {
    report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|finding| filter(finding))
        .flat_map(|finding| finding["files"].as_array().unwrap())
        .map(|file| file["path"].as_str().unwrap())
        .collect()
}

#[test]
#[ignore = "requires the pinned Node clone detector and validation Python toolchain"]
fn detects_exact_renamed_and_structural_copies_with_stable_reports() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let copied = RUST
        .replace("    ", "  ")
        .replace("let next", "// Formatting and comments do not hide copies.\n        let next");
    write_tree(
        root,
        &[
            ("crates/example/src/original.rs", RUST),
            ("crates/example/src/copied.rs", &copied),
            (
                "crates/example/src/renamed.rs",
                &RUST.replace("total", "result").replace("previous", "prior").replace("19", "23"),
            ),
            (
                "crates/example/src/structural.rs",
                &RUST.replace("total ^= previous;", "total ^= previous;\n        total += seed;"),
            ),
            ("scripts/original.py", PYTHON),
            ("scripts/copied.py", &PYTHON.replace("    ", "  ")),
            ("scripts/renamed.py", &PYTHON.replace("total", "result").replace("19", "23")),
            ("scripts/fixtures/excluded.py", PYTHON),
            ("scripts/results/excluded.py", PYTHON),
            ("crates/example/target/excluded.rs", RUST),
            ("third-party/vendor/src/excluded.rs", RUST),
            ("fuzz/fuzz_targets/unique.rs", "fn main() {}\n"),
        ],
    );
    successful(
        python()
            .args([
                "-c",
                r#"import sys
from pathlib import Path
from script_support import load_script
scan = load_script("check-duplicates.py").scan
root = Path(sys.argv[1])
for report, mode in (("exact", "exact"), ("near", "near"), ("repeat", "near")):
    scan(root, root / "reports" / report, mode)"#,
            ])
            .arg(root),
    );

    let exact = fs::read(root.join("reports/exact/findings.json")).unwrap();
    let near = fs::read(root.join("reports/near/findings.json")).unwrap();
    assert_eq!(near, fs::read(root.join("reports/repeat/findings.json")).unwrap());
    let exact: Value = serde_json::from_slice(&exact).unwrap();
    let near: Value = serde_json::from_slice(&near).unwrap();
    let exact_paths = paths(&exact, |_| true);
    assert!(exact_paths.contains("crates/example/src/copied.rs") && exact_paths.contains("scripts/copied.py"));
    let near_paths = paths(&near, |_| true);
    assert!(exact_paths.union(&near_paths).all(|name| !name.contains("excluded")));
    let renamed = paths(&near, |finding| finding["kind"] == "renamed");
    assert!(renamed.contains("crates/example/src/renamed.rs") && renamed.contains("scripts/renamed.py"));
    assert!(paths(&near, |finding| finding["method"] == "ast").contains("crates/example/src/structural.rs"));
    let stable = near.to_string();
    assert!(!stable.contains(root.to_str().unwrap()) && !stable.contains("detectionDate"), "{stable}");
}
