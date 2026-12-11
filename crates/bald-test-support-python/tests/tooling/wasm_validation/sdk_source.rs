use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use super::super::{evaluate, successful, workspace};

const PATCH: &str = "--- /dev/null\n+++ b/llvm/added.txt\n@@ -0,0 +1 @@\n+added\n";

fn hash(path: &Path) -> Value {
    evaluate(
        "from hashlib import sha256\nfrom pathlib import Path\nresult = sha256(Path(data).read_bytes()).hexdigest()",
        json!(path),
    )
}

fn toolchains() -> Value {
    evaluate("result = load_script('build-wasm-llvm-sdk.py').TOOLCHAINS", Value::Null)
}

fn archive(root: &Path, revision: &Value, symlink_component: &str) -> PathBuf {
    let prefix = format!("llvm-project-{}", revision.as_str().unwrap());
    let tree = root.join(&prefix);
    for component in ["llvm", "cmake", "third-party", "clang"] {
        let directory = tree.join(component);
        fs::create_dir_all(&directory).unwrap();
        fs::write(directory.join("CMakeLists.txt"), b"test").unwrap();
    }
    let test = tree.join(symlink_component).join("test");
    fs::create_dir(&test).unwrap();
    symlink("/outside/source", test.join("external")).unwrap();
    let archive = root.join("source.tar");
    successful(Command::new("tar").arg("-cf").arg(&archive).arg("-C").arg(root).arg(prefix));
    archive
}

fn extract(archive: &Path, source: &Path, options: Value) -> Value {
    evaluate(
        r#"
import os, subprocess, tarfile
from pathlib import Path
from unittest.mock import patch
extract_source = load_script("build-wasm-llvm-sdk.py").extract_source
options = data["options"]
if "exclude" in options:
    options["exclude"] = tuple(options["exclude"])
if "patch" in options:
    options["patch"] = Path(options["patch"])
with patch.dict(os.environ, data["env"]):
    try:
        extract_source(Path(data["archive"]), Path(data["source"]), **options)
        result = None
    except (RuntimeError, subprocess.CalledProcessError, tarfile.FilterError) as error:
        result = [type(error).__name__, str(error)]
"#,
        json!({
            "archive": archive, "source": source, "options": options["extract"].as_object().cloned().unwrap_or_default(),
            "env": options["env"].as_object().cloned().unwrap_or_default(),
        }),
    )
}

fn assert_error(result: &Value, kind: &str, message: &str) {
    assert_eq!(result[0], kind, "{result}");
    assert!(result[1].as_str().unwrap().contains(message), "{result}");
}

fn assert_no_staging_directories(root: &Path) {
    let entries = fs::read_dir(root).unwrap();
    assert!(
        entries.into_iter().all(|entry| !entry.unwrap().file_name().to_string_lossy().starts_with(".llvm-source-"))
    );
}

#[test]
#[ignore = "requires managed Python, git, and tar"]
fn patch_ignores_enclosing_checkout_and_git_environment() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    successful(Command::new("git").args(["init", "--quiet"]).arg(root));
    let archive = archive(root, &toolchains()["emscripten-4.0.14"][0], "clang");
    let source = root.join("source");
    let patch = root.join("reuse.patch");
    fs::write(&patch, PATCH).unwrap();
    assert_eq!(
        extract(
            &archive,
            &source,
            json!({"extract": {"patch": patch}, "env": {"GIT_DIR": root.join(".git"), "GIT_WORK_TREE": root}})
        ),
        Value::Null
    );
    assert_eq!(fs::read_to_string(source.join("llvm/added.txt")).unwrap(), "added\n");
    assert!(!root.join("llvm").exists());
}

#[test]
#[ignore = "requires managed Python, git, and tar"]
fn source_patch_is_atomic_and_cannot_be_reused_as_pristine() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let archive = archive(root, &toolchains()["emscripten-4.0.14"][0], "clang");
    let source = root.join("source");
    let patch = root.join("reuse.patch");
    fs::write(&patch, PATCH).unwrap();
    let patched = json!({"extract": {"patch": patch}});
    assert_eq!(extract(&archive, &source, patched.clone()), Value::Null);
    assert_eq!(fs::read_to_string(source.join("llvm/added.txt")).unwrap(), "added\n");
    assert_eq!(fs::read_to_string(source.join(".bald-source-patch")).unwrap().trim(), hash(&patch));
    assert_eq!(extract(&archive, &source, patched.clone()), Value::Null);
    assert_error(&extract(&archive, &source, Value::Null), "RuntimeError", "source patch differs");
    fs::write(&patch, "not a patch\n").unwrap();
    assert_error(&extract(&archive, &source, patched.clone()), "RuntimeError", "source patch differs");
    let unpublished = root.join("failed-source");
    assert_error(&extract(&archive, &unpublished, patched), "CalledProcessError", "");
    assert!(!unpublished.exists());
    assert_no_staging_directories(root);
}

#[test]
#[ignore = "requires managed Python and tar"]
fn source_extraction_selects_only_required_subtrees() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let versions = toolchains();
    let archive = archive(root, &versions["emscripten-4.0.14"][0], "clang");
    let source = root.join("source");
    assert_eq!(extract(&archive, &source, Value::Null), Value::Null);
    for component in ["llvm", "cmake", "third-party"] {
        assert_eq!(fs::read(source.join(component).join("CMakeLists.txt")).unwrap(), b"test");
    }
    assert!(!source.join("clang").exists());
    let excluded = root.join("excluded");
    assert_eq!(extract(&archive, &excluded, json!({"extract": {"exclude": ["cmake/"]}})), Value::Null);
    assert!(excluded.join("llvm/CMakeLists.txt").is_file());
    assert!(!excluded.join("cmake/CMakeLists.txt").exists());
}

#[test]
#[ignore = "requires managed Python and tar"]
fn source_extraction_uses_selected_wasi_sdk_revision() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let versions = toolchains();
    let revision = &versions["wasi-sdk-33"][0];
    let archive = archive(root, revision, "clang");
    let source = root.join("source");
    assert_eq!(extract(&archive, &source, json!({"extract": {"revision": revision}})), Value::Null);
    assert_eq!(fs::read(source.join("llvm/CMakeLists.txt")).unwrap(), b"test");
    assert!(!source.join("clang").exists());
}

#[test]
#[ignore = "requires managed Python and tar"]
fn unsafe_required_source_is_rejected_before_publication() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let archive = archive(root, &toolchains()["emscripten-4.0.14"][0], "llvm");
    let source = root.join("source");
    assert_error(&extract(&archive, &source, Value::Null), "AbsoluteLinkError", "");
    assert!(!source.exists());
    assert_no_staging_directories(root);
}

fn sdk_fixture(root: &Path, patch: Option<&Path>) -> PathBuf {
    fs::write(root.join("source.tar.gz"), b"checked source").unwrap();
    fs::create_dir_all(root.join("source/llvm")).unwrap();
    fs::write(root.join("source/llvm/LICENSE.TXT"), "LLVM license").unwrap();
    if let Some(patch) = patch {
        fs::write(root.join("source/.bald-source-patch"), format!("{}\n", hash(patch).as_str().unwrap())).unwrap();
    }
    fs::create_dir(root.join("install")).unwrap();
    root.join("install/bald-sdk.json")
}

fn build(root: &Path, args: Value, options: Value) -> Value {
    evaluate(
        r#"
import hashlib, subprocess
from pathlib import Path
from unittest.mock import patch
builder = load_script("build-wasm-llvm-sdk.py")
root = Path(data["root"])
options = data["options"] or {}
overrides = {}
if (root / "source.tar.gz").is_file():
    sha = hashlib.sha256((root / "source.tar.gz").read_bytes()).hexdigest()
    overrides["TOOLCHAINS"] = {name: (rev, sha) for name, (rev, _) in builder.TOOLCHAINS.items()}
if options.get("patch"):
    overrides["GUID_REUSE_PATCH"] = Path(options["patch"])
if options.get("recipe"):
    overrides["__file__"] = options["recipe"]
failure = subprocess.CalledProcessError(1, "cmake") if options.get("fail") else None
with patch.dict(builder.main.__globals__, overrides), \
     patch.object(sys, "argv", ["build-sdk", "--directory", str(root), *data["args"]]), \
     patch.object(subprocess, "run", side_effect=failure) as run:
    error = None
    try:
        builder.main()
    except (RuntimeError, SystemExit, subprocess.CalledProcessError) as exc:
        error = [type(exc).__name__, str(exc)]
    result = {"error": error, "commands": [call.args[0] for call in run.call_args_list]}
"#,
        json!({"root": root, "args": args, "options": options}),
    )
}

fn stamp(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
#[ignore = "requires managed Python"]
fn sdk_cache_rejects_changed_recipe_patch_toolchain_and_failed_builds() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let patch = root.join("reuse.patch");
    fs::write(&patch, "patch identity").unwrap();
    let path = sdk_fixture(root, Some(&patch));
    let opts = json!({"patch": patch});
    let run = |args, opts| build(root, args, opts);
    assert_eq!(run(json!([]), opts.clone())["error"], Value::Null);
    assert_eq!(stamp(&path)["source_patch_sha256"], hash(&patch));
    let reused = run(json!([]), opts.clone());
    assert_eq!(reused["error"], Value::Null);
    assert_eq!(reused["commands"].as_array().unwrap().len(), 1);

    let recipe = root.join("recipe.py");
    fs::write(&recipe, "# changed recipe\n").unwrap();
    let changed = run(json!([]), json!({"patch": patch, "recipe": recipe}));
    assert_error(&changed["error"], "RuntimeError", "SDK identity differs");

    fs::remove_file(&path).unwrap();
    let failed = run(json!([]), json!({"patch": patch, "fail": true}));
    assert_error(&failed["error"], "CalledProcessError", "");
    assert!(!path.exists());
    assert_eq!(run(json!([]), opts.clone())["error"], Value::Null);

    let changed = run(json!(["--toolchain", "wasi-sdk-33"]), opts.clone());
    assert_error(&changed["error"], "RuntimeError", "SDK identity differs");
    fs::write(&patch, "changed patch").unwrap();
    let changed = run(json!([]), opts);
    assert_error(&changed["error"], "RuntimeError", "SDK identity differs");
}

#[test]
#[ignore = "requires managed Python"]
fn build_plan_preserves_each_pinned_producer_identity() {
    let versions = toolchains();
    let recipe = workspace().join("scripts/build-wasm-llvm-sdk.py");
    let patch = workspace().join("scripts/llvm-thinlto-guid-reuse.patch");
    for (name, version) in versions.as_object().unwrap() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let path = sdk_fixture(root, (name == "emscripten-4.0.14").then_some(patch.as_path()));
        let args = json!(["--toolchain", name]);
        let result = build(root, args.clone(), Value::Null);
        assert_eq!(result["error"], Value::Null);
        let revision = version[0].as_str().unwrap();
        let configure = result["commands"][0].as_array().unwrap();
        assert!(configure.contains(&json!("-DLLVM_APPEND_VC_REV=ON")));
        assert!(configure.contains(&json!(format!("-DLLVM_FORCE_VC_REVISION={revision}"))));
        let mut saved = stamp(&path);
        assert_eq!(saved["revision"], revision);
        assert_eq!(saved["recipe_sha256"], hash(&recipe));
        if name == "wasi-sdk-33" {
            assert!(configure.contains(&json!("-DLLVM_VERSION_SUFFIX=-wasi-sdk")));
            assert_eq!(saved["version_suffix"], "-wasi-sdk");
        } else {
            assert!(!configure.iter().any(|arg| arg.as_str().unwrap().starts_with("-DLLVM_VERSION_SUFFIX=")));
            assert_eq!(saved["version_suffix"], Value::Null);
        }
        assert_eq!(saved["host_lto"], "off");
        assert_eq!(saved["profile_sha256"], Value::Null);
        saved["recipe_sha256"] = json!("0".repeat(64));
        fs::write(&path, saved.to_string()).unwrap();
        assert_error(&build(root, args, Value::Null)["error"], "RuntimeError", "SDK identity differs");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn host_optimization_flags_and_profile_identity() {
    for instrumented in [false, true] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let patch = workspace().join("scripts/llvm-thinlto-guid-reuse.patch");
        let path = sdk_fixture(root, Some(&patch));
        let profile = root.join("training.profdata");
        fs::write(&profile, "merged profile").unwrap();
        let mut args = vec!["--host-lto", "thin", "--linker", "ld.lld-18"];
        if instrumented {
            args.push("--instrument");
        } else {
            args.extend(["--pgo-profile", profile.to_str().unwrap()]);
        }
        let result = build(root, json!(args), Value::Null);
        assert_eq!(result["error"], Value::Null);
        let configure = result["commands"][0].as_array().unwrap();
        for arg in ["-DLLVM_ENABLE_LTO=Thin", "-DLLVM_USE_LINKER=ld.lld-18"] {
            assert!(configure.contains(&json!(arg)));
        }
        let instrument = if instrumented { "IR" } else { "OFF" };
        let profile_path =
            if instrumented { String::new() } else { profile.canonicalize().unwrap().display().to_string() };
        assert!(configure.contains(&json!(format!("-DLLVM_BUILD_INSTRUMENTED={instrument}"))));
        assert!(configure.contains(&json!(format!("-DLLVM_PROFDATA_FILE={profile_path}"))));
        let saved = stamp(&path);
        assert_eq!(saved["instrumented"], instrumented);
        assert_eq!(saved["profile_sha256"], if instrumented { Value::Null } else { hash(&profile) });
        assert_eq!(build(root, json!(args), Value::Null)["commands"].as_array().unwrap().len(), 1);
        if instrumented {
            args.pop();
        } else {
            fs::write(&profile, "different profile").unwrap();
        }
        assert_error(&build(root, json!(args), Value::Null)["error"], "RuntimeError", "SDK identity differs");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn invalid_profile_options_fail_before_build() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let empty = root.join("empty.profdata");
    fs::write(&empty, "").unwrap();
    for args in [
        json!(["--pgo-profile", root.join("missing")]),
        json!(["--pgo-profile", empty]),
        json!(["--instrument", "--pgo-profile", empty]),
        json!(["--thinlto-guid-reuse"]),
    ] {
        let result = build(root, args, Value::Null);
        assert_error(&result["error"], "SystemExit", "2");
        assert_eq!(result["commands"], json!([]));
    }
}
