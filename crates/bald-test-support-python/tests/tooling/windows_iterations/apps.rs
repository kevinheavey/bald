use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{assert_error, git, iteration, rewrite_preserving_mtime, write_json};

fn apps(body: &str, input: Value) -> Value {
    iteration("bench-iterate-windows-apps.py", body, input)
}

const INPUT_CACHE: &str = r#"
    common = iteration.common
    source = root / "input.obj"
    inputs = [common.record(source)]
    manifest = {"schema": common.SCHEMA, "prepared": True, "inputs": inputs,
                "input_content_sha256": common.content_identity(inputs)}
    state = root / "inputs.json"
    def check(**options):
        try:
            return iteration.check_inputs(manifest, state, **options)[0]["mode"]
        except ValueError as error:
            return [type(error).__name__, str(error)]
"#;

#[test]
#[ignore = "requires managed Python"]
fn verifies_first_use_and_invalidates_changed_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("input.obj"), "original").unwrap();
    let result = apps(
        &format!(
            r#"{INPUT_CACHE}
    with patch.object(common, "verify_inputs", wraps=common.verify_inputs) as verify:
        result = [check(), check(), verify.call_count, check(fresh=True), verify.call_count]
        source.write_bytes(b"changed input bytes")
        result.extend([check(), check()])
"#
        ),
        json!({"root": root}),
    );
    assert_eq!(
        &result.as_array().unwrap()[..5],
        json!(["full-content", "metadata-cache", 1, "full-content", 2]).as_array().unwrap()
    );
    for error in [&result[5], &result[6]] {
        assert_error(error, "ValueError", "Captured input changed");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn racing_inputs_cannot_populate_cache_and_manifest_changes_are_detected() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("input.obj"), "original").unwrap();
    let result = apps(
        &format!(
            r#"{INPUT_CACHE}
    with patch.object(common, "verify_inputs", side_effect=lambda _: source.write_bytes(b"changed input bytes")):
        result = [check(), state.exists()]
    source.write_bytes(b"original")
    result.append(check())
    manifest["prepared"] = False
    result.append(check())
"#
        ),
        json!({"root": root}),
    );
    assert_error(&result[0], "ValueError", "changed during verification");
    assert_eq!(result[1], false);
    assert_eq!(result[2], "full-content");
    assert_error(&result[3], "ValueError", "preparation");
}

fn inventory(root: &Path) -> Value {
    apps("    result = iteration.common.source_inventory(root)", json!({"root": root}))
}

#[test]
#[ignore = "requires managed Python and git"]
fn source_cache_tracks_preserved_mtimes_deleted_files_and_patched_dependencies() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    git(root, &["init", "-q"]);
    let path = root.join("crates/driver/lib.rs");
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, "before").unwrap();
    let before = inventory(root);
    rewrite_preserving_mtime(&path, "after!");
    let after = inventory(root);
    git(root, &["add", "crates"]);
    fs::remove_file(&path).unwrap();
    let deleted = inventory(root);
    assert_eq!(deleted.get("crates/driver/lib.rs"), Some(&Value::Null));
    let patch = root.join("third-party/patch/lib.rs");
    fs::create_dir_all(patch.parent().unwrap()).unwrap();
    fs::write(patch, "patched dependency").unwrap();
    let result = apps(
        r#"
    packages = data["packages"]
    result = [iteration.affected_packages(before, after, packages, root) for before, after in data["pairs"]]
"#,
        json!({
            "root": root,
            "packages": [
                {"name": "driver", "source": null, "manifest_path": root.join("crates/driver/Cargo.toml")},
                {"name": "patch", "source": null, "manifest_path": root.join("third-party/patch/Cargo.toml")},
            ],
            "pairs": [[before, after], [after, deleted], [deleted, inventory(root)], [{}, {"Cargo.lock": "changed"}]]
        }),
    );
    assert_eq!(result, json!([["driver"], ["driver"], ["patch"], ["driver", "patch"]]));
}

const RECLAMATION: &str = r#"
    executable = root / "app.exe"
    artifacts = iteration.common.output_artifacts(executable)
    sample = {"exit_code": 0, "artifacts": artifacts,
              "validation": {"passed": True, "debug": {"passed": True},
                             "runtime": [{"exit_code": 0}], "artifacts": artifacts}}
    report = {"samples": [sample]}
    path = root / "iteration.json"
    def reclaim():
        try:
            iteration.reclaim(sample, executable, path, report)
        except ValueError as error:
            return [type(error).__name__, str(error)]
"#;

fn outputs(root: &Path) {
    fs::write(root.join("app.exe"), b"executable").unwrap();
    fs::write(root.join("app.exe.pdb"), b"debug").unwrap();
}

#[test]
#[ignore = "requires managed Python"]
fn reclamation_requires_proof_and_independent_hashes() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    outputs(root);
    let result = apps(
        &format!(
            r#"{RECLAMATION}
    sample["validation"]["debug"]["passed"] = False
    result = [reclaim(), executable.exists()]
    sample["validation"]["debug"]["passed"] = True
    (root / "app.exe.pdb").write_bytes(b"changed")
    result.append(reclaim())
"#
        ),
        json!({"root": root}),
    );
    assert_error(&result[0], "ValueError", "unvalidated");
    assert_eq!(result[1], true);
    assert_error(&result[2], "ValueError", "changed before reclamation");
    assert!(root.join("app.exe").exists());
}

#[test]
#[ignore = "requires managed Python"]
fn successful_reclamation_keeps_audit_and_unrelated_files() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    outputs(root);
    fs::write(root.join("scored.exe"), b"keep").unwrap();
    let result = apps(
        &format!(
            r#"{RECLAMATION}
    iteration.reclaim(sample, executable, path, report)
    result = [sample["artifacts"], iteration.read_state(path)["samples"][0]["reclamation"]]
"#
        ),
        json!({"root": root}),
    );
    assert!(!root.join("app.exe").exists());
    assert!(!root.join("app.exe.pdb").exists());
    assert!(root.join("scored.exe").exists());
    assert_eq!(result[1]["independently_verified"], result[0]);
    assert_eq!(result[1]["removed"].as_array().unwrap().len(), 2);
}

#[test]
#[ignore = "requires managed Python"]
fn failed_build_invalidates_previous_success_state() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let state = root.join("state/build/iteration-state.json");
    fs::create_dir_all(state.parent().unwrap()).unwrap();
    fs::create_dir(root.join("run")).unwrap();
    write_json(&state, &json!({"sources": {"crates/lib.rs": "old"}, "configuration": "old"}));
    let result = apps(
        r#"
    import subprocess
    outputs = ["rustc version", b'{"packages": []}', b"patch", b""]
    with patch.object(iteration.common, "source_inventory", return_value={"crates/lib.rs": "new"}), \
         patch.object(subprocess, "check_output", side_effect=outputs), \
         patch.object(subprocess, "run", side_effect=subprocess.CalledProcessError(1, "cargo")):
        try:
            iteration.build(root, root / "state", root / "run", {})
            result = None
        except subprocess.CalledProcessError as error:
            result = error.returncode
"#,
        json!({"root": root}),
    );
    assert_eq!(result, 1);
    assert!(!state.exists());
}
