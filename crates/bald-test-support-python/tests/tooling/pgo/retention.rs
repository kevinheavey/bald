use std::fmt::Write;
use std::fs;

use serde_json::json;

use super::super::evaluate;

fn profile(records: &[(&str, u64, u64)]) -> String {
    let mut result = "# IR level Instrumentation Flag\n:ir\n".to_owned();
    for (index, (name, hash, count)) in records.iter().enumerate() {
        if index > 0 {
            result.push('\n');
        }
        writeln!(result, "{name}\n# Func Hash:\n{hash}\n# Num Counters:\n1\n# Counter Values:\n{count}").unwrap();
    }
    result
}

fn retain(prior: &[(&str, u64, u64)], fresh: &[(&str, u64, u64)]) -> ((usize, usize), String) {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let prior_path = root.join("prior.txt");
    let fresh_path = root.join("fresh.txt");
    let output = root.join("output.txt");
    fs::write(&prior_path, profile(prior)).unwrap();
    fs::write(&fresh_path, profile(fresh)).unwrap();
    let counts = evaluate(
        r#"from pathlib import Path
module = load_script("pgo_retain_unchanged.py")
result = module.retain_unchanged_records(*map(Path, data))"#,
        json!([prior_path, fresh_path, output]),
    );
    (serde_json::from_value(counts).unwrap(), fs::read_to_string(output).unwrap())
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn retains_only_matching_symbols_and_function_hashes() {
    let prior = [
        ("_RINvCsOLD_4same", 11, 101),
        ("_RINvCsOLD_7changed", 12, 102),
        ("crate.0123456789abcdef-cgu.0;legacy", 13, 103),
    ];
    let fresh = [
        ("_RINvCsNEW_4same", 11, 201),
        ("_RINvCsNEW_7changed", 99, 202),
        ("crate.fedcba9876543210-cgu.0;legacy", 13, 203),
        ("_RINvCsNEW_3new", 14, 204),
    ];
    let (counts, actual) = retain(&prior, &fresh);
    assert_eq!(counts, (2, 2));
    assert_eq!(
        actual,
        profile(&[
            ("_RINvCsNEW_4same", 11, 101),
            ("_RINvCsNEW_7changed", 99, 202),
            ("crate.fedcba9876543210-cgu.0;legacy", 13, 103),
            ("_RINvCsNEW_3new", 14, 204),
        ])
    );
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn keeps_fresh_counts_for_ambiguous_normalized_symbols() {
    let fresh = [("_RINvCsNEW_4same", 11, 201)];
    let (counts, actual) = retain(&[("_RINvCsONE_4same", 11, 101), ("_RINvCsTWO_4same", 11, 102)], &fresh);
    assert_eq!(counts, (0, 1));
    assert_eq!(actual, profile(&fresh));
}
