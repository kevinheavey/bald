use std::fs;
use std::path::Path;

use serde_json::json;

use super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn capture_shares_inputs_across_link_sets_and_records_libraries_for_single_links() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    fs::create_dir(root.join("lib")).unwrap();
    fs::write(root.join("lib/kernel32.lib"), b"!<arch>\n").unwrap();
    fs::write(root.join("main.obj"), b"object").unwrap();
    evaluate(
        r#"import os
from pathlib import Path
capture = load_script("capture-windows-link.py").capture
root = Path(data)
libpath = f"/LIBPATH:{root / 'lib'}"
os.environ["LIB"] = ""
for name in ("a", "b"):
    capture(["main.obj", libpath, f"/OUT:{name}.exe"], root, root / "set/links" / name,
            name, inputs=root / "set/inputs")
capture(["main.obj", libpath], root, root / "capture", "fixture")
result = None"#,
        json!(root),
    );
    let manifest = |path| -> serde_json::Value { serde_json::from_slice(&fs::read(root.join(path)).unwrap()).unwrap() };
    let first = manifest("set/links/a/capture.json");
    let second = manifest("set/links/b/capture.json");
    let input = first["arguments"][0].as_str().unwrap();
    assert_eq!(second["arguments"][0], input);
    assert_eq!(fs::read_dir(root.join("set/inputs")).unwrap().count(), 1);
    let inputs = first["inputs"].as_array().unwrap();
    assert_eq!(inputs.len(), 1);
    assert_eq!(Path::new(inputs[0]["path"].as_str().unwrap()).file_name().unwrap(), "main.obj");
    let directories = first["library_directories"].as_array().unwrap();
    assert_eq!(directories.len(), 1);
    assert_eq!(
        fs::canonicalize(directories[0].as_str().unwrap()).unwrap(),
        fs::canonicalize(root.join("lib")).unwrap()
    );
    let single = manifest("capture/capture.json");
    assert!(single["inputs"].as_array().unwrap().iter().any(|input| {
        Path::new(input["path"].as_str().unwrap()).file_name().is_some_and(|name| name == "kernel32.lib")
    }));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn link_sets_validate_cli_operands_and_resolve_replay_kinds() {
    let result = evaluate(
        r#"import argparse
from pathlib import Path
bench = load_script("bench-windows-link-sets.py", "bench_link_sets")
arm, pile, bad_piles = data
def parse_bad(value):
    try:
        bench.parse_pile(value)
    except argparse.ArgumentTypeError as e:
        return type(e).__name__
result = {"arm": bench.parse_arm(arm)[0], "pile": [str(x) for x in bench.parse_pile(pile)],
          "expected_path": str(Path(pile.rsplit(":", 1)[0]).resolve()),
          "bad": [parse_bad(value) for value in bad_piles],
          "replay": [bench.replay_kind(name) for name in ("rad-large-pages", "main")]}"#,
        json!([r"base=C:\x\bald.exe", r"D:\w\curl-capture:12", ["missing", r"D:\w:0", r"D:\w:x"]]),
    );
    assert_eq!(result["arm"], "base");
    assert_eq!(result["pile"][0], result["expected_path"]);
    assert_eq!(result["pile"][1], "12");
    assert_eq!(result["bad"], json!(["ArgumentTypeError", "ArgumentTypeError", "ArgumentTypeError"]));
    assert_eq!(result["replay"], json!(["rad-large-pages", "bald"]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn link_set_summary_pairs_trials_with_the_first_arm() {
    let row = |makespan, cpu| {
        json!({
            "makespan_seconds": makespan, "cpu_seconds": cpu, "median_link_seconds": 0.1, "peak_commit_bytes": 1_u64 << 30,
        })
    };
    let result = evaluate(
        r#"bench = load_script("bench-windows-link-sets.py", "bench_link_sets")
result = bench.summarize(data, "base")"#,
        json!({"base": [row(1.0, 10.0), row(2.0, 20.0)], "candidate": [row(0.5, 5.0), row(1.0, 10.0)]}),
    );
    assert_eq!(result["candidate"]["makespan_seconds_over_base"], 0.5);
    assert_eq!(result["candidate"]["cpu_seconds_over_base"], 0.5);
    assert_eq!(result["base"]["peak_commit_gib"], 1.0);
    assert!(!result["base"].as_object().unwrap().contains_key("makespan_seconds_over_base"));
}
