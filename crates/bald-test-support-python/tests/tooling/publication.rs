use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde_json::{Value, json};

use super::{evaluate, run_with_timeout, workspace};

fn release_tool(code: &str, input: Value) -> Value {
    evaluate(
        &format!(
            r#"
import argparse, datetime, io, os, shutil, subprocess, tempfile, urllib.error
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch
release = load_script("publish-crate.py")
with redirect_stdout(sys.stderr):
{code}
"#
        ),
        input,
    )
}

fn package(root: &Path, name: &str, version: &str, dependencies: &[(&str, Option<&str>, &str)]) -> Value {
    let dir = root.join(name);
    fs::create_dir_all(&dir).unwrap();
    let manifest = dir.join("Cargo.toml");
    fs::write(&manifest, format!("[package]\nname = {name:?}\nversion = {version:?}\n")).unwrap();
    let dependencies = dependencies
        .iter()
        .map(|(name, kind, req)| json!({"name": name, "kind": kind, "req": req}))
        .collect::<Vec<_>>();
    json!({"id": name, "name": name, "version": version, "manifest_path": manifest, "publish": null,
           "targets": [{"kind": ["lib"]}], "features": {}, "rust_version": "1.88", "dependencies": dependencies})
}

fn single(root: &Path, package: &Value, versions: Value, publish: bool, fail_at: u32) -> Value {
    release_tool(
        r#"
    root = Path(data["root"])
    commands = []
    def run(command, cwd):
        commands.append([command, str(cwd)])
        if len(commands) == data["fail_at"]:
            raise subprocess.CalledProcessError(100, command)
    args = argparse.Namespace(package="example", target=data["targets"], publish=data["publish"],
                              allow_dirty=data["allow_dirty"])
    error = None
    with patch.object(release, "workspace_package", return_value=data["package"]), \
         patch.object(release, "registry_crate", return_value=data["versions"]), \
         patch.object(release, "run", side_effect=run):
        try:
            release.release(args, root)
        except (release.ReleaseError, subprocess.CalledProcessError) as e:
            error = str(e)
    result = {"commands": [command for command, _ in commands], "cwd": [cwd for _, cwd in commands], "error": error}
"#,
        json!({"root": root, "package": package, "versions": versions, "publish": publish, "fail_at": fail_at,
               "targets": package.get("test_targets").cloned().unwrap_or(json!([])),
               "allow_dirty": package.get("test_allow_dirty").cloned().unwrap_or(json!(false))}),
    )
}

fn messages(row: &Value, field: &str) -> String {
    row[field].as_str().unwrap_or_default().to_owned()
}

fn commands(row: &Value) -> Vec<Vec<String>> {
    serde_json::from_value(row["commands"].clone()).unwrap()
}

fn steps(commands: &[Vec<String>]) -> Vec<&str> {
    commands.iter().map(|command| command[1].as_str()).collect()
}

#[test]
#[ignore = "requires managed Python"]
fn first_library_release_checks_msrv_before_establishing_the_baseline() {
    let temp = tempfile::tempdir().unwrap();
    let mut example = package(temp.path(), "example", "1.0.0", &[]);
    let initial = single(temp.path(), &example, Value::Null, false, 0);
    assert_eq!(initial["error"], Value::Null);
    let commands = commands(&initial);
    assert_eq!(steps(&commands), ["run", "publish"]);
    assert_eq!(commands[0][..5], ["rustup", "run", "1.88.0", "cargo", "check"]);
    assert_eq!(&commands[1][commands[1].len() - 3..], ["--package", "example", "--dry-run"]);
    assert_eq!(initial["cwd"], json!([temp.path(), temp.path()]));

    example["version"] = json!("1.0.1");
    let library = single(temp.path(), &example, Value::Null, false, 0);
    assert!(messages(&library, "error").contains("1.0.0"));
    assert_eq!(library["commands"], json!([]));

    example["targets"] = json!([{"kind": ["bin"]}]);
    let binary = single(temp.path(), &example, Value::Null, false, 0);
    assert_eq!(binary["error"], Value::Null);
    assert_eq!(steps(&self::commands(&binary)), ["run", "publish"]);
}

#[test]
#[ignore = "requires managed Python"]
fn existing_release_checks_the_selected_package_before_packaging() {
    let temp = tempfile::tempdir().unwrap();
    let mut example = package(temp.path(), "example", "1.0.1", &[]);
    let versions = json!([{"num": "1.0.0"}]);
    let dry_run = single(temp.path(), &example, versions.clone(), false, 0);
    let dry_commands = commands(&dry_run);
    assert_eq!(steps(&dry_commands), ["run", "semver-checks", "publish"]);
    assert!(dry_commands[1].iter().any(|arg| arg == "--default-features"));
    assert!(dry_commands[2].iter().any(|arg| arg == "--dry-run"));
    for command in dry_commands {
        assert!(!command.iter().any(|arg| arg == "--workspace"));
        assert_eq!(command.windows(2).find(|args| args[0] == "--package").unwrap()[1], "example");
    }

    example["test_allow_dirty"] = json!(true);
    let upload = single(temp.path(), &example, versions, true, 0);
    let upload_commands = commands(&upload);
    assert_eq!(steps(&upload_commands), ["run", "semver-checks", "publish"]);
    assert!(upload_commands[2].iter().any(|arg| arg == "--allow-dirty"));
    assert!(!upload_commands[2].iter().any(|arg| arg == "--dry-run"));
}

#[test]
#[ignore = "requires managed Python"]
fn publication_stops_on_existing_versions_or_failed_checks() {
    let temp = tempfile::tempdir().unwrap();
    let mut example = package(temp.path(), "example", "1.0.1", &[]);
    let yanked = single(temp.path(), &example, json!([{"num": "1.0.1", "yanked": true}]), false, 0);
    assert!(messages(&yanked, "error").contains("already published"));
    assert_eq!(yanked["commands"], json!([]));

    let versions = json!([{"num": "1.0.0"}]);
    for (fail_at, expected) in [(1, &["run"][..]), (2, &["run", "semver-checks"][..])] {
        let failure = single(temp.path(), &example, versions.clone(), true, fail_at);
        assert!(messages(&failure, "error").contains("returned non-zero exit status 100"));
        assert_eq!(steps(&commands(&failure)), expected);
    }

    example.as_object_mut().unwrap().remove("rust_version");
    let failure = single(temp.path(), &example, versions, true, 0);
    assert!(messages(&failure, "error").contains("rust-version"));
    assert_eq!(failure["commands"], json!([]));
}

#[test]
#[ignore = "requires managed Python"]
fn all_feature_and_target_combinations_finish_before_upload() {
    let temp = tempfile::tempdir().unwrap();
    let mut example = package(temp.path(), "example", "1.0.1", &[]);
    let versions = json!([{"num": "1.0.0"}]);
    let targets = ["x86_64-unknown-linux-gnu", "aarch64-apple-darwin"];
    example["features"] = json!({"default": ["cli"], "cli": []});
    example["test_targets"] = json!(targets);
    let complete = commands(&single(temp.path(), &example, versions.clone(), true, 0));
    assert_eq!(complete.len(), 8);
    assert_eq!(complete[7][1], "publish");
    assert!(complete[1..7].iter().all(|cmd| cmd[1] == "semver-checks"));
    for target in targets {
        assert_eq!(
            complete[1..7].iter().filter(|cmd| cmd.windows(2).any(|args| args == ["--target", target])).count(),
            3
        );
    }
    let failure = commands(&single(temp.path(), &example, versions, true, 5));
    assert_eq!(failure.len(), 5);
    assert!(!steps(&failure).contains(&"publish"));
}

#[test]
#[ignore = "requires managed Python"]
fn metadata_requires_an_exact_workspace_library_with_its_own_version() {
    let temp = tempfile::tempdir().unwrap();
    let mut example = package(temp.path(), "example", "1.0.0", &[]);
    let manifest = PathBuf::from(example["manifest_path"].as_str().unwrap());
    let release_metadata = |pkg: &Value, names: &[&str]| {
        release_tool(
            r#"
    metadata = {"workspace_members": ["example"], "packages": [data["package"]]}
    def check(name):
        try:
            return release.workspace_package(Path(data["root"]), "cargo", name)["name"]
        except release.ReleaseError as e:
            return str(e)
    with patch.object(subprocess, "check_output", return_value=json.dumps(metadata)):
        result = [check(name) for name in data["names"]]
"#,
            json!({"root": temp.path(), "package": pkg, "names": names}),
        )
    };
    let names = release_metadata(&example, &["example", "*", "outside-workspace"]);
    assert_eq!(names[0], "example");
    for name in [1, 2] {
        assert_ne!(names[name], "example");
    }
    example["publish"] = json!([]);
    assert!(release_metadata(&example, &["example"])[0].as_str().unwrap().contains("publish"));
    example["publish"] = Value::Null;
    example["targets"] = json!([{"kind": ["bin"]}]);
    assert!(release_metadata(&example, &["example"])[0].as_str().unwrap().contains("librar"));
    example["targets"] = json!([{"kind": ["lib"]}]);
    fs::write(manifest, "[package]\nname = \"example\"\nversion.workspace = true\n").unwrap();
    assert!(release_metadata(&example, &["example"])[0].as_str().unwrap().contains("own version"));

    let versions =
        release_tool("    result = [release.toolchain(version) for version in data]", json!(["1.88", "1.88.2"]));
    assert_eq!(versions, json!(["1.88.0", "1.88.2"]));
}

fn publish_order(packages: &[Value]) -> Value {
    release_tool(
        r#"
    try:
        result = [package["name"] for package in release.publish_order(data)]
    except release.ReleaseError as e:
        result = str(e)
"#,
        json!(packages),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn publication_order_handles_build_dependencies_versioned_dev_dependencies_and_cycles() {
    let temp = tempfile::tempdir().unwrap();
    let package = |name, deps| package(temp.path(), name, "1.0.0", deps);
    let packages = [
        package("top", &[("middle", None, "^1.0.0")]),
        package(
            "middle",
            &[("base", Some("build"), "^1.0.0"), ("tested", Some("dev"), "^1.0.0"), ("path-only", Some("dev"), "*")],
        ),
        package("tested", &[]),
        package("base", &[]),
        package("path-only", &[("top", None, "^1.0.0")]),
    ];
    let order = publish_order(&packages);
    let order = order.as_array().unwrap();
    for (before, after) in [("base", "middle"), ("tested", "middle"), ("middle", "top"), ("top", "path-only")] {
        assert!(order.iter().position(|p| p == before).unwrap() < order.iter().position(|p| p == after).unwrap());
    }
    let cycle = publish_order(&[package("a", &[("b", None, "^1")]), package("b", &[("a", None, "^1")])]);
    assert!(cycle.as_str().unwrap().contains("cycle"));
    let mut support = package("support", &[]);
    support["publish"] = json!([]);
    let required = publish_order(&[package("a", &[("support", None, "^1")]), support.clone()]);
    assert!(required.as_str().unwrap().contains("not publishable"));
    assert_eq!(publish_order(&[package("a", &[("support", Some("dev"), "*")]), support]), json!(["a"]));
}

fn batch(root: &Path, packages: &[Value], options: Value) -> Value {
    release_tool(
        r#"
    root = Path(data["root"])
    opts = data["options"]
    args = argparse.Namespace(package=None, all=True, target=[], publish=opts.get("publish", False),
                              allow_dirty=False, limit=opts.get("limit"), keep_going=opts.get("keep_going", False),
                              published=None, hold=opts.get("hold", []))
    if "published" in opts:
        args.published = root / "published.txt"
        args.published.write_text("".join(f"{n} {v}\n" for n, v in opts["published"]))
    lookups = []
    def registry(name):
        lookups.append(name)
        return opts.get("registry", {}).get(name)
    steps, sleeps, refused, targets = [], [], set(), []
    def upload(command, cwd):
        name = command[command.index("--package") + 1]
        step = "msrv" if command[0] == "rustup" else "dry-run" if "--dry-run" in command else command[1]
        steps.append([name, step])
        if step == "publish":
            if name in opts.get("fail", []):
                raise subprocess.CalledProcessError(101, command)
            if name in opts.get("refuse", []) and name not in refused:
                refused.add(name)
                raise release.RateLimited(600)
    def sleep(delay):
        sleeps.append(delay)
    real_mkdtemp = tempfile.mkdtemp
    def mkdtemp(**kwargs):
        path = real_mkdtemp(dir=root, **kwargs)
        targets.append(path)
        return path
    error = None
    output = io.StringIO()
    with patch.object(release, "workspace_packages", return_value=data["packages"]), \
         patch.object(release, "registry_crate", side_effect=registry), \
         patch.object(release, "run", side_effect=upload), \
         patch.object(release, "upload_once", side_effect=upload), \
         patch.object(release.tempfile, "mkdtemp", side_effect=mkdtemp), \
         redirect_stdout(output):
        try:
            release.release_all(args, root, pause=0, sleep=sleep, clock=lambda: sum(sleeps))
        except (release.ReleaseError, subprocess.CalledProcessError) as e:
            error = str(e)
    result = {"steps": steps, "sleeps": sleeps, "error": error, "output": output.getvalue(), "lookups": lookups,
              "targets_created": len(targets), "targets_left": [p for p in targets if Path(p).exists()]}
"#,
        json!({"root": root, "packages": packages, "options": options}),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn first_binary_release_keeps_its_version_after_the_bald_placeholder() {
    let temp = tempfile::tempdir().unwrap();
    let mut bald = package(temp.path(), "bald", "1.1.0", &[]);
    let mut wasm = package(temp.path(), "bald-wasm", "1.0.2", &[]);
    for binary in [&mut bald, &mut wasm] {
        binary["targets"] = json!([{"kind": ["bin"]}]);
    }
    let packages = [bald, wasm];
    let first = batch(temp.path(), &packages, json!({"registry": {"bald": [{"num": "0.0.1"}]}}));
    assert_eq!(first["error"], Value::Null);
    assert_eq!(
        first["steps"],
        json!([["bald", "msrv"], ["bald", "dry-run"], ["bald-wasm", "msrv"], ["bald-wasm", "dry-run"]])
    );
    assert!(messages(&first, "output").contains("bald 1.1.0"));
    assert!(messages(&first, "output").contains("bald-wasm 1.0.2"));

    let later = batch(temp.path(), &packages, json!({"registry": {"bald": [{"num": "1.0.0"}, {"num": "0.0.1"}]}}));
    assert!(messages(&later, "error").contains("no Rust library API"));
    assert_eq!(later["steps"], json!([]));
}

#[test]
#[ignore = "requires managed Python"]
fn first_library_release_after_a_placeholder_is_1_0_0_without_a_semver_check() {
    let temp = tempfile::tempdir().unwrap();
    let registry = json!({"registry": {"reserved": [{"num": "0.0.1"}]}});
    let first = batch(temp.path(), &[package(temp.path(), "reserved", "1.0.0", &[])], registry.clone());
    assert_eq!(first["error"], Value::Null);
    assert_eq!(first["steps"], json!([["reserved", "msrv"], ["reserved", "dry-run"]]));
    assert!(messages(&first, "output").contains("first 1.0.0 release"));

    let bumped = batch(temp.path(), &[package(temp.path(), "reserved", "1.1.0", &[])], registry);
    assert!(messages(&bumped, "error").contains("first publication must be version 1.0.0"));
    assert_eq!(bumped["steps"], json!([]));
}

#[test]
#[ignore = "requires managed Python"]
fn dry_run_and_upload_obey_dependencies_and_limits() {
    let temp = tempfile::tempdir().unwrap();
    let package = |name, deps| package(temp.path(), name, "1.0.0", deps);
    let done = package("done", &[]);
    let ready = package("ready", &[("done", None, "^1")]);
    let later = package("later", &[("ready", None, "^1")]);
    let dry =
        batch(temp.path(), &[done.clone(), ready, later.clone()], json!({"registry": {"done": [{"num": "1.0.0"}]}}));
    assert_eq!(dry["error"], Value::Null);
    assert_eq!(dry["steps"], json!([["ready", "msrv"], ["ready", "dry-run"]]));
    let upload = batch(temp.path(), &[later, package("ready", &[])], json!({"publish": true}));
    assert_eq!(upload["error"], Value::Null);
    assert_eq!(
        upload["steps"],
        json!([["ready", "msrv"], ["ready", "publish"], ["later", "msrv"], ["later", "publish"]])
    );

    let packages = [
        done,
        package("first", &[("done", None, "^1")]),
        package("second", &[("first", None, "^1")]),
        package("third", &[]),
    ];
    let limited =
        batch(temp.path(), &packages, json!({"publish": true, "limit": 2, "registry": {"done": [{"num": "1.0.0"}]}}));
    assert_eq!(limited["error"], Value::Null);
    let uploads = limited["steps"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| row[1] == "publish")
        .map(|row| &row[0])
        .collect::<Vec<_>>();
    assert_eq!(uploads, ["third", "first"]);
}

#[test]
#[ignore = "requires managed Python"]
fn known_published_versions_skip_their_lookups_and_unblock_dependents() {
    let temp = tempfile::tempdir().unwrap();
    let packages = [
        package(temp.path(), "done", "1.0.0", &[]),
        package(temp.path(), "next", "1.0.0", &[("done", None, "^1")]),
        package(temp.path(), "stale", "2.0.0", &[]),
    ];
    let run = batch(
        temp.path(),
        &packages,
        json!({"publish": true, "published": [["done", "1.0.0"], ["stale", "1.0.0"]],
               "registry": {"stale": [{"num": "1.0.0"}]}}),
    );
    assert_eq!(run["error"], Value::Null);
    // Only the listed version counts: stale's 2.0.0 is still looked up and released.
    let sorted = |rows: Vec<&Value>| {
        let mut names = rows.into_iter().map(|v| v.as_str().unwrap().to_owned()).collect::<Vec<_>>();
        names.sort_unstable();
        names
    };
    assert_eq!(sorted(run["lookups"].as_array().unwrap().iter().collect()), ["next", "stale"]);
    let uploads = run["steps"].as_array().unwrap().iter().filter(|row| row[1] == "publish").map(|row| &row[0]);
    assert_eq!(sorted(uploads.collect()), ["next", "stale"]);
}

#[test]
#[ignore = "requires managed Python"]
fn held_crates_and_their_dependents_are_never_uploaded() {
    let temp = tempfile::tempdir().unwrap();
    let packages = [
        package(temp.path(), "lib", "1.0.0", &[]),
        package(temp.path(), "tool", "1.0.0", &[("lib", None, "^1")]),
        package(temp.path(), "wrapper", "1.0.0", &[("tool", None, "^1")]),
        package(temp.path(), "other", "1.0.0", &[]),
    ];
    let run = batch(temp.path(), &packages, json!({"publish": true, "hold": ["tool"]}));
    assert_eq!(run["error"], Value::Null);
    let uploads = run["steps"].as_array().unwrap().iter().filter(|row| row[1] == "publish").map(|row| &row[0]);
    let mut uploads = uploads.map(|v| v.as_str().unwrap().to_owned()).collect::<Vec<_>>();
    uploads.sort_unstable();
    assert_eq!(uploads, ["lib", "other"]);
    let output = run["output"].as_str().unwrap();
    assert!(output.contains("1 crates wait for held crates: tool"), "{output}");
    assert!(output.contains("Held back: tool"), "{output}");
}

#[test]
#[ignore = "requires managed Python"]
fn registry_prerequisites_and_keep_going_preserve_independent_work() {
    let temp = tempfile::tempdir().unwrap();
    let first_party = [
        package(
            temp.path(),
            "bald-a",
            "1.0.0",
            &[("bald-rayon", None, "^1.12.0"), ("anyhow", None, "^1"), ("bald-b", None, "^1")],
        ),
        package(temp.path(), "bald-b", "1.0.0", &[("bald-rayon-core", Some("dev"), "^1.13")]),
    ];
    assert_eq!(
        release_tool("    result = release.outside_prerequisites(data)", json!(first_party)),
        json!({"bald-rayon": "^1.12.0"})
    );
    let missing = batch(temp.path(), &first_party, json!({"publish": true}));
    assert!(messages(&missing, "error").contains("publish bald-rayon"));
    assert_eq!(missing["steps"], json!([]));

    let broken = package(temp.path(), "broken", "1.0.0", &[]);
    let failure = batch(temp.path(), std::slice::from_ref(&broken), json!({"publish": true, "fail": ["broken"]}));
    assert!(messages(&failure, "error").contains("returned non-zero exit status 101"));
    assert_eq!(failure["targets_created"], 1);
    assert_eq!(failure["targets_left"], json!([]));

    let packages = [
        broken,
        package(temp.path(), "needs-broken", "1.0.0", &[("broken", None, "^1")]),
        package(temp.path(), "independent", "1.0.0", &[]),
    ];
    let after = batch(temp.path(), &packages, json!({"publish": true, "keep_going": true, "fail": ["broken"]}));
    assert_eq!(after["error"], Value::Null);
    assert_eq!(
        after["steps"],
        json!([["broken", "msrv"], ["broken", "publish"], ["independent", "msrv"], ["independent", "publish"]])
    );
    let output = messages(&after, "output");
    assert!(output.contains("Skipped broken"));
    assert!(output.contains("1 crates wait for crates that failed: broken"));
}

#[test]
#[ignore = "requires managed Python"]
fn registry_rate_limits_delay_new_crates_while_existing_versions_proceed() {
    let temp = tempfile::tempdir().unwrap();
    let packages = [
        package(temp.path(), "a-new", "1.0.0", &[]),
        package(temp.path(), "b-new", "1.0.0", &[]),
        package(temp.path(), "c-version", "1.1.0", &[]),
        package(temp.path(), "d-version", "1.1.0", &[("b-new", None, "^1")]),
        package(temp.path(), "e-new", "1.0.0", &[]),
    ];
    let result = batch(
        temp.path(),
        &packages,
        json!({"publish": true, "refuse": ["b-new"], "registry": {
        "c-version": [{"num": "1.0.0"}], "d-version": [{"num": "1.0.0"}]}}),
    );
    assert_eq!(result["error"], Value::Null);
    let order = result["steps"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| row[1] == "publish")
        .map(|row| &row[0])
        .collect::<Vec<_>>();
    assert_eq!(order, ["a-new", "b-new", "c-version", "b-new", "e-new", "d-version"]);
    assert_eq!(result["sleeps"], json!([600]));
    assert_eq!(result["steps"].as_array().unwrap().iter().filter(|row| **row == json!(["e-new", "msrv"])).count(), 1);
}

#[test]
#[ignore = "requires managed Python"]
fn retry_delays_follow_crates_io_and_only_rate_limited_uploads_retry() {
    let temp = tempfile::tempdir().unwrap();
    let result = release_tool(
        r#"
    now = datetime.datetime(2026, 11, 29, 10, 0, tzinfo=datetime.timezone.utc)
    limited = "status 429 Too Many Requests: You have published too many new crates in a short period of time."
    notice = limited + " Please try again after Sun, 29 Nov 2026 10:10:00 GMT or email help@crates.io"
    # A build that failed at line 429 is no rate limit.
    broken = "error[E0308]: mismatched types\n429 |     source: &Source<'_>,\nerror: failed to verify package tarball"
    delays = [release.retry_delay(message, now) for message in [notice, limited, broken]]
    def upload(*results):
        sleeps = []
        error = None
        with patch.object(subprocess, "run", side_effect=[
                subprocess.CompletedProcess([], code, "", diagnostic) for code, diagnostic in results]) as run:
            try:
                release.upload_waiting(["cargo", "publish"], Path(data), sleep=sleeps.append)
            except subprocess.CalledProcessError as e:
                error = e.returncode
        return [run.call_count, sleeps, error]
    result = [delays, upload((101, limited), (0, "")), upload((101, broken))]
"#,
        json!(temp.path()),
    );
    assert_eq!(result, json!([[605.0, 600.0, null], [2, [600.0], null], [1, [], 101]]));
}

#[test]
#[ignore = "requires managed Python"]
fn cleanup_only_removes_batch_artifacts_when_disk_space_is_low() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    for directory in ["msrv", "target/package", "target/semver-checks", "target/debug"] {
        fs::create_dir_all(root.join(directory)).unwrap();
    }
    let plenty = release_tool(
        r#"
    root = Path(data["root"])
    targets = {"1.97.0": str(root / "msrv")}
    available = release.LOW_DISK_BYTES - data["bytes_below_limit"]
    release.free_build_space(root, targets, disk_usage=lambda path: shutil._ntuple_diskusage(0, 0, available))
    result = targets
"#,
        json!({"root": root, "bytes_below_limit": 0}),
    );
    assert_eq!(plenty, json!({"1.97.0": root.join("msrv")}));
    assert!(root.join("msrv").exists());

    let low = release_tool(
        r#"
    root = Path(data)
    targets = {"1.97.0": str(root / "msrv")}
    release.free_build_space(root, targets,
        disk_usage=lambda path: shutil._ntuple_diskusage(0, 0, release.LOW_DISK_BYTES - 1))
    result = targets
"#,
        json!(root),
    );
    assert_eq!(low, json!({}));
    for directory in ["msrv", "target/package", "target/semver-checks"] {
        assert!(!root.join(directory).exists(), "{directory}");
    }
    assert!(root.join("target/debug").exists());
}

#[test]
#[ignore = "requires managed Python"]
fn startup_removes_only_build_directories_whose_run_has_ended() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    // Untagged directories predate the owner's PID in the name.
    for directory in ["bald-msrv-100-abc", "bald-msrv-200-def", "bald-msrv-legacy", "other-100-ghi"] {
        fs::create_dir_all(root.join(directory)).unwrap();
    }
    release_tool(
        r#"
    release.remove_orphaned_build_directories(data, alive=lambda pid: pid == 200)
    result = None
"#,
        json!(root),
    );
    assert!(!root.join("bald-msrv-100-abc").exists());
    assert!(root.join("bald-msrv-200-def").exists());
    assert!(!root.join("bald-msrv-legacy").exists());
    assert!(root.join("other-100-ghi").exists());
}

#[test]
#[ignore = "requires managed Python"]
fn limit_requires_a_positive_batch_size() {
    let result = release_tool(
        r#"
    def check(args):
        error = io.StringIO()
        with redirect_stderr(error):
            try:
                return release.main(args)
            except SystemExit as e:
                return [e.code, error.getvalue()]
    result = [check(args) for args in data]
"#,
        json!([["bald-error", "--limit", "2"], ["--all", "--limit", "0"]]),
    );
    for row in result.as_array().unwrap() {
        assert_eq!(row[0], 2);
        assert!(row[1].as_str().unwrap().contains("--limit needs --all and a positive number"));
    }
}

#[test]
#[ignore = "requires managed Python"]
fn registry_distinguishes_missing_versions_from_failed_lookups() {
    let result = release_tool(
        r#"
    def lookup(responses):
        waits = []
        with patch.object(urllib.request, "urlopen", side_effect=responses) as fetch:
            try:
                versions = release.registry_crate("example", sleep=waits.append)
                error = None
            except release.ReleaseError as e:
                versions, error = None, str(e)
        return [versions, error, waits, fetch.call_count]
    def http(code):
        return urllib.error.HTTPError("https://crates.io/", code, "failure", {}, None)
    counts = [1, 1, 1, release.LOOKUP_ATTEMPTS]
    status = [lookup([http(code) for _ in range(count)]) for code, count in zip(data["http"], counts)]
    offline = lookup([urllib.error.URLError("offline") for _ in range(release.LOOKUP_ATTEMPTS)])
    response = lambda document: io.StringIO(json.dumps(document))
    after_timeout = lookup([TimeoutError("read timed out"), response(data["documents"][0])])
    result = {"status": status, "offline": offline, "timeout": after_timeout,
              "documents": [lookup([response(doc)]) for doc in data["documents"]]}
"#,
        json!({"http": [404, 403, 429, 500],
               "documents": [{"versions": [{"num": "1.0.0"}]}, {"versions": []}, {}, [], {"versions": [{"missing": "version"}]}]}),
    );
    assert_eq!(result["status"][0], json!([null, null, [], 1]));
    for (index, status) in [(1, "HTTP 403"), (2, "HTTP 429"), (3, "HTTP 500")] {
        assert!(result["status"][index][1].as_str().unwrap().contains(status));
    }
    assert_eq!(result["status"][1][2], json!([]));
    assert_eq!(result["status"][2][2], json!([]));
    assert_eq!(result["status"][3][2], json!([60, 60, 60, 60]));
    assert_eq!(result["offline"][2], json!([60, 60, 60, 60]));
    assert_eq!(result["offline"][3], 5);
    let versions = json!([{"num": "1.0.0"}]);
    assert_eq!(result["timeout"], json!([versions, null, [60], 2]));
    assert_eq!(result["documents"][0][0], versions);
    for row in &result["documents"].as_array().unwrap()[1..] {
        assert!(row[1].as_str().unwrap().contains("no usable version history"));
    }
}

#[test]
#[ignore = "runs cargo-semver-checks when installed"]
fn semver_checker_rejects_removed_apis_on_patch_releases_and_allows_major_breaks() {
    let cargo = || {
        let mut command = Command::new("cargo");
        command.current_dir(workspace());
        command
    };
    if !run_with_timeout(cargo().args(["semver-checks", "--version"]), Duration::from_secs(30)).status.success() {
        eprintln!("skipping: API probes: cargo-semver-checks unavailable");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let baseline = temp.path().join("baseline");
    let current = temp.path().join("current");
    let write = |dir: &Path, version: &str, source: &str| {
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname = \"bald-semver-probe\"\nversion = {version:?}\nedition = \"2024\"\n"),
        )
        .unwrap();
        fs::write(dir.join("src/lib.rs"), source).unwrap();
    };

    write(&baseline, "1.0.0", "pub fn existing() {}\n");
    for (version, source, success) in [
        ("1.0.1", "pub fn existing() { let _ = 1; }\n", true),
        ("1.0.1", "pub fn replacement() {}\n", false),
        ("2.0.0", "pub fn replacement() {}\n", true),
    ] {
        write(&current, version, source);
        let output = run_with_timeout(
            cargo()
                .args(["semver-checks", "--manifest-path"])
                .arg(current.join("Cargo.toml"))
                .arg("--baseline-root")
                .arg(&baseline)
                .args(["--package", "bald-semver-probe", "--default-features"])
                .env("CARGO_TARGET_DIR", temp.path().join("target")),
            Duration::from_secs(180),
        );
        let diagnostic =
            format!("{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.status.success(), success, "{diagnostic}");
        if !success {
            assert!(diagnostic.contains("function_missing"), "{diagnostic}");
        }
    }
}
