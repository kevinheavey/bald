use std::collections::BTreeSet;
use std::fs;

use serde_json::json;

use super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn macho_scorecards_use_published_captures_and_replay_llvm_at_o2() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    fs::write(root.join("exe.args"), "-O3\n-arch\narm64\n").unwrap();
    let result = evaluate(
        r#"from pathlib import Path
scorecard = load_script("bench-macho-captures.py")
path, other, bald = data
published = json.loads((Path(scorecard.SCRIPTS) / "artifacts.json").read_text())
result = {"llvm": scorecard.read_args(Path(path), llvm=True),
          "normal": scorecard.read_args(Path(path), llvm=False),
          "ratios": [scorecard.ratio(other, bald), scorecard.ratio(other, bald)],
          "selected": sorted(set(scorecard.SCORECARD) | set(scorecard.EXTRA)),
          "published": sorted(published["captures-macos-arm64"])}"#,
        json!([root.join("exe.args"), [15.0, 16.5, 15.2, 15.9, 15.4], [10.0, 11.0, 10.5, 10.2, 10.8]]),
    );
    assert_eq!(result["llvm"], json!(["-O2", "-arch", "arm64"]));
    assert_eq!(result["normal"], json!(["-O3", "-arch", "arm64"]));
    let ratios = result["ratios"].as_array().unwrap();
    assert_eq!(ratios[0], ratios[1]);
    let [point, low, high]: [f64; 3] = serde_json::from_value(ratios[0].clone()).unwrap();
    assert!((point - 15.4 / 10.5).abs() < 5e-8 && low <= point && high >= point, "{ratios:?}");
    let selected: BTreeSet<String> = serde_json::from_value(result["selected"].clone()).unwrap();
    let published: BTreeSet<String> = serde_json::from_value(result["published"].clone()).unwrap();
    assert!(selected.is_subset(&published), "{:?}", selected.difference(&published));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn macho_capture_expands_response_files_and_filelists() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    fs::write(root.join("list"), "a.o\nb.o\n").unwrap();
    let spaced = root.join("with space.o");
    fs::write(root.join("args.rsp"), format!("-arch arm64 '{}'\n", spaced.display())).unwrap();
    let arguments = json!([
        format!("@{}", root.join("args.rsp").display()),
        "-filelist",
        format!("{},/objects", root.join("list").display()),
        "-filelist",
        root.join("list"),
        "-o",
        "out"
    ]);
    let result = evaluate(r#"result = load_script("capture-macho-link.py").expand(data)"#, arguments);
    assert_eq!(result, json!(["-arch", "arm64", spaced, "/objects/a.o", "/objects/b.o", "a.o", "b.o", "-o", "out"]));
}
