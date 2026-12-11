use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{assert_error, git, iteration, rewrite_preserving_mtime, write_json};

fn chromium(body: &str, input: Value) -> Value {
    iteration("bench-iterate-chromium-windows.py", body, input)
}

const VALIDATION: &str = r#"
    sample, proof, context = (data[key] for key in ("sample", "proof", "context"))
    cache = {}
    fresh = Mock(return_value=proof)
    path = root / "iteration.json"
    def validate(force=False):
        try:
            return iteration.validate_sample(sample, context, cache, path, fresh, force)["mode"]
        except RuntimeError as error:
            return [type(error).__name__, str(error)]
"#;

fn validation(root: &Path, body: &str) -> Value {
    chromium(
        &format!("{VALIDATION}{body}"),
        json!({
            "root": root,
            "sample": {"exit_code": 0, "outputs": [{"sha256": "dll"}, {"sha256": "pdb"}, {"sha256": "lib"}]},
            "proof": {"runtime": {"exit_code": 0, "timed_out": false, "dll_sha256": "dll"},
                      "debug": {"passed": true, "dll_sha256": "dll", "pdb_sha256": "pdb"}},
            "context": {"runtime": "original", "probes": "original"},
        }),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn identical_outputs_and_context_reuse_successful_native_checks() {
    let temp = tempfile::tempdir().unwrap();
    let result = validation(
        temp.path(),
        "    result = [validate(), validate(), fresh.call_count, validate(True), fresh.call_count]",
    );
    assert_eq!(result, json!(["fresh", "reused", 1, "fresh", 2]));
}

#[test]
#[ignore = "requires managed Python"]
fn every_output_and_context_change_requires_fresh_validation() {
    let temp = tempfile::tempdir().unwrap();
    let result = validation(
        temp.path(),
        r#"
    from copy import deepcopy
    result = [validate()]
    original = deepcopy(sample)
    for index in range(3):
        sample = deepcopy(original)
        sample["outputs"][index]["sha256"] = "changed"
        changed = deepcopy(proof)
        if index == 0:
            changed["runtime"]["dll_sha256"] = changed["debug"]["dll_sha256"] = "changed"
        if index == 1:
            changed["debug"]["pdb_sha256"] = "changed"
        fresh.return_value = changed
        result.append(validate())
    sample = original
    fresh.return_value = proof
    for key in ["runtime", "probes"]:
        context[key] = "changed"
        result.append(validate())
"#,
    );
    assert_eq!(result, json!(vec!["fresh"; 6]));
}

#[test]
#[ignore = "requires managed Python"]
fn invalid_cached_or_new_proof_cannot_certify_outputs() {
    let temp = tempfile::tempdir().unwrap();
    let result = validation(
        temp.path(),
        r#"
    from copy import deepcopy
    result = [validate()]
    key = next(iter(cache))
    cache[key]["validation"] = {"debug": {"passed": False}}
    result.append(validate())
    wrong = deepcopy(proof)
    wrong["debug"]["pdb_sha256"] = "wrong"
    fresh.return_value = wrong
    result.extend([validate(True), cache[key]["validation"], proof])
"#,
    );
    assert_eq!(result[0], "fresh");
    assert_eq!(result[1], "fresh");
    assert_error(&result[2], "RuntimeError", "does not match");
    assert_eq!(result[3], result[4]);
}

fn fingerprint(root: &Path) -> Value {
    chromium("    result = iteration.source_fingerprint(root)", json!({"root": root}))
}

#[test]
#[ignore = "requires managed Python and git"]
fn source_fingerprint_detects_changed_bytes_with_preserved_mtime_and_deletions() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    git(root, &["init", "-q"]);
    fs::create_dir(root.join("crates")).unwrap();
    let source = root.join("crates/source.rs");
    fs::write(&source, "before").unwrap();
    let before = fingerprint(root);
    rewrite_preserving_mtime(&source, "after!");
    assert_ne!(before, fingerprint(root));
    git(root, &["add", "crates"]);
    let before = fingerprint(root);
    fs::remove_file(source).unwrap();
    assert_ne!(before, fingerprint(root));
}

#[test]
#[ignore = "requires managed Python and git"]
fn source_fingerprint_includes_local_patched_dependencies() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    git(root, &["init", "-q"]);
    let patch = root.join("third-party/dependency/lib.rs");
    fs::create_dir_all(patch.parent().unwrap()).unwrap();
    fs::write(&patch, "before").unwrap();
    let before = fingerprint(root);
    fs::write(patch, "after!").unwrap();
    assert_ne!(before, fingerprint(root));
}

#[test]
#[ignore = "requires managed Python"]
fn reference_requires_completed_comparison_with_matching_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let path = root.join("comparison-20260906/comparison.json");
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    let context =
        json!({"input_inventory_sha256": "inputs", "response_sha256": "response", "chromium_revision": "revision"});
    let mut report = context.clone();
    report.as_object_mut().unwrap().extend(
        json!({
            "complete": true, "all_samples_match_validated_dll_pdb": true,
            "revision": "candidate", "medians_seconds": {"bald": 45, "rad": 30}
        })
        .as_object()
        .unwrap()
        .clone(),
    );
    let input = json!({"root": root, "path": path, "context": context});
    write_json(&path, &report);
    let found = chromium("    result = iteration.reference_report(root, data['context'], None)", input.clone());
    assert_eq!(found["path"], json!(path));
    for (field, value) in [
        ("complete", json!(false)),
        ("kind", json!("iteration")),
        ("all_samples_match_validated_dll_pdb", json!(false)),
        ("input_inventory_sha256", json!("different")),
        ("response_sha256", json!("different")),
    ] {
        let mut changed = report.clone();
        changed[field] = value;
        write_json(&path, &changed);
        let result = chromium(
            r#"
    result = [iteration.reference_report(root, data["context"], None)]
    try:
        result.append(iteration.reference_report(root, data["context"], Path(data["path"])))
    except RuntimeError as error:
        result.append([type(error).__name__, str(error)])
"#,
            input.clone(),
        );
        assert_eq!(result[0], Value::Null, "{field}");
        assert_error(&result[1], "RuntimeError", "completed comparison");
    }
}

fn runtime_inventory(root: &Path) -> Value {
    chromium(
        r#"
    paths = iteration.runtime_files(root)
    result = [sorted(p.name for p in paths), iteration.content_inventory(paths, root)]
"#,
        json!({"root": root}),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn runtime_files_match_probes_and_content_changes_invalidate_inventory() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    for name in ["chrome.exe", "support.dll", "chrome.dll", "chrome-bald-check.dll", "chrome-lld-repro.dll"] {
        fs::write(root.join(name), "before").unwrap();
    }
    fs::create_dir(root.join("locales")).unwrap();
    fs::write(root.join("locales/en.pak"), "locale").unwrap();
    let before = runtime_inventory(root);
    assert_eq!(before[0], json!(["chrome.exe", "en.pak", "support.dll"]));
    rewrite_preserving_mtime(&root.join("support.dll"), "after!");
    assert_ne!(before[1], runtime_inventory(root)[1]);
}

#[test]
#[ignore = "requires managed Python"]
fn iteration_cannot_be_finalized_as_a_competitive_comparison() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write_json(&root.join("iteration.json"), &json!({"kind": "iteration", "complete": true}));
    let result = chromium(
        r#"
    try:
        result = iteration.benchmark.validate_report(root, root, root / "iteration.json")
    except RuntimeError as error:
        result = [type(error).__name__, str(error)]
"#,
        json!({"root": root}),
    );
    assert_error(&result, "RuntimeError", "not a competitive comparison");
}

#[test]
#[ignore = "requires managed Python"]
fn build_lock_rejects_overlap_and_is_released() {
    let temp = tempfile::tempdir().unwrap();
    let result = chromium(
        r#"
    result = []
    with iteration.benchmark.exclusive_build(root):
        try:
            with iteration.benchmark.exclusive_build(root):
                result.append("overlap")
        except RuntimeError as error:
            result.append([type(error).__name__, str(error)])
    with iteration.benchmark.exclusive_build(root):
        result.append("reacquired")
"#,
        json!({"root": temp.path()}),
    );
    assert_error(&result[0], "RuntimeError", "Another benchmark");
    assert_eq!(result[1], "reacquired");
}
