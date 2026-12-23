use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use super::super::{evaluate, executable, rewrite_preserving_mtime, successful};

fn corpus(body: &str, data: Value) -> Value {
    evaluate(
        &format!(
            r#"
from pathlib import Path
from contextlib import redirect_stdout
from unittest.mock import patch
import large_cpp_corpus as corpus
with redirect_stdout(sys.stderr):
    root = Path(data["root"])
{body}
"#
        ),
        data,
    )
}

fn assert_error(result: &Value, kind: &str, message: &str) {
    assert_eq!(result[0], kind, "{result}");
    assert!(result[1].as_str().unwrap().contains(message), "{result}");
}

#[test]
#[ignore = "requires managed Python"]
fn effective_icf_requirement_respects_option_order_and_quoting() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let response = root.join("rsp");
    for (text, required) in [
        ("--icf=all", true),
        ("--icf all", true),
        ("--icf=all --icf=none", false),
        ("--icf=none --icf=all", true),
        ("'path with --icf=all'", false),
        ("-Map=contains--icf=all", false),
    ] {
        fs::write(&response, text).unwrap();
        let result = corpus("    result = corpus.captured_requires_icf(root / 'rsp')", json!({"root": root}));
        assert_eq!(result, required, "{text}");
    }
}

fn create_workload(root: &Path, name: &str, contents: &[u8]) {
    let directory = root.join(name);
    fs::create_dir_all(&directory).unwrap();
    fs::write(directory.join("rsp"), b"input.o\n").unwrap();
    fs::write(directory.join("input.o"), contents).unwrap();
}

fn save_inventory(root: &Path, suite: &str) -> PathBuf {
    let path = corpus(
        r#"
    corpus.save_inventory(root, data["suite"])
    result = str(root / corpus.inventory_name(data["suite"]))
"#,
        json!({"root": root, "suite": suite}),
    );
    PathBuf::from(path.as_str().unwrap())
}

fn pin_article_inventory(root: &Path) -> Vec<String> {
    let names: Vec<String> =
        serde_json::from_value(corpus("    result = corpus.WORKLOADS", json!({"root": root}))).unwrap();
    for name in &names {
        create_workload(root, name, b"original");
    }
    fs::copy(save_inventory(root, "article"), root.join("pinned.gz")).unwrap();
    names
}

fn verify(root: &Path, workloads: Option<&[String]>) -> Value {
    corpus(
        r#"
    with patch.object(corpus, "PINNED_MANIFEST", root / "pinned.gz"):
        try:
            options = {} if data["workloads"] is None else {"workloads": data["workloads"]}
            corpus.verify_inventory(root, **options)
            result = None
        except (RuntimeError, ValueError) as error:
            result = [type(error).__name__, str(error)]
"#,
        json!({"root": root, "workloads": workloads}),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn one_workload_verification_keeps_full_pinned_manifest() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let names = pin_article_inventory(root);
    for name in &names[1..] {
        fs::remove_dir_all(root.join(name)).unwrap();
    }
    let selected = Some(&names[..1]);
    assert_eq!(verify(root, selected), Value::Null);
    assert_error(&verify(root, None), "RuntimeError", "missing required");
    let extra = root.join(&names[0]).join("extra.o");
    fs::write(&extra, b"unlisted").unwrap();
    assert_error(&verify(root, selected), "RuntimeError", "inputs changed");
    fs::remove_file(extra).unwrap();
    fs::write(root.join(&names[0]).join("input.o"), b"modified").unwrap();
    assert_error(&verify(root, selected), "RuntimeError", "inputs changed");
    assert_error(&verify(root, Some(&["not-in-suite".into()])), "ValueError", "known workloads");
}

#[test]
#[ignore = "requires managed Python and Linux shared memory"]
fn trace_keeps_regular_shared_memory_inputs() {
    let shared = Path::new("/dev/shm");
    if !shared.is_dir() {
        eprintln!("skipping: shared-memory trace check: /dev/shm unavailable");
        return;
    }
    let temp = tempfile::tempdir_in(shared).unwrap();
    let root = temp.path();
    let source = root.join("input.o");
    fs::write(&source, b"object").unwrap();
    let text = [
        source.as_path(),
        Path::new("/dev/null"),
        Path::new("/proc/self/maps"),
        Path::new("/sys/kernel/uevent_seqnum"),
    ]
    .into_iter()
    .map(|p| format!("openat(AT_FDCWD, \"{p}\", O_RDONLY) = 3<{p}>", p = p.display()))
    .collect::<Vec<_>>()
    .join("\n");
    fs::write(root.join("trace"), text).unwrap();
    let result = corpus(
        r#"
    from bench_manifest import parse_strace_inputs
    source = root / "input.o"
    trace = root / "trace"
    result = [[str(p) for p in parse_strace_inputs(trace)], [str(p) for p in parse_strace_inputs(trace, [source])]]
"#,
        json!({"root": root}),
    );
    assert_eq!(result, json!([[source], []]));
}

#[test]
#[ignore = "requires managed Python"]
fn combined_win_gate_rejects_errors_ties_and_missing_results() {
    let win = json!({"errors": [], "paired_b_over_a_ci95": [1.01, 1.05]});
    let result = evaluate(
        r#"
module = load_script("bench-corpus.py")
result = [module.captured_all_wins(rows) for rows in data]
"#,
        json!([
            [win], [], [{}], [{"errors": ["failed"], "paired_b_over_a_ci95": [1.01, 1.05]}],
            [win, {"paired_b_over_a_ci95": [0.99, 1.1]}]
        ]),
    );
    assert_eq!(result, json!([true, false, false, false, false]));
}

#[test]
#[ignore = "requires managed Python"]
fn changed_bytes_and_rewritten_manifest_are_rejected() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let names = pin_article_inventory(root);
    assert_eq!(verify(root, None), Value::Null);
    rewrite_preserving_mtime(&root.join(&names[0]).join("input.o"), "modified");
    assert_error(&verify(root, None), "RuntimeError", "inputs changed");
    save_inventory(root, "article");
    assert_error(&verify(root, None), "RuntimeError", "pinned corpus");
}

#[test]
#[ignore = "requires managed Python"]
fn reused_output_validation_detects_stale_bytes() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let output = root.join("output");
    fs::write(&output, b"fresh bytes and padding\0\0").unwrap();
    let restore = root.join("restore");
    executable(&restore, "#!/bin/sh\nprintf 'fresh bytes and padding\\0\\0' > output\n");
    let check = |command: Value| {
        corpus(
            r#"
    import os
    from large_cpp_validate import validate_reused_bytes
    try:
        result = validate_reused_bytes(data["command"], root, root / "output", os.environ)
    except RuntimeError as error:
        result = [type(error).__name__, str(error)]
"#,
            json!({"root": root, "command": command}),
        )
    };
    assert_eq!(check(json!([restore]))["poisoned_reuse"], "passed");
    assert_error(&check(json!(["/usr/bin/true"])), "RuntimeError", "stale bytes");
}

#[test]
#[ignore = "requires managed Python and tar"]
fn preparer_extracts_only_pinned_workloads_and_rejects_bad_archive() {
    let suites = evaluate("import large_cpp_corpus as corpus\nresult = corpus.SUITES", Value::Null);
    for (suite, names) in suites.as_object().unwrap() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let source = root.join("bench");
        for name in names.as_array().unwrap().iter().map(|n| n.as_str().unwrap()).chain(["unrelated"]) {
            create_workload(&source, name, name.as_bytes());
        }
        let archive = root.join("bench.tar.gz");
        successful(Command::new("tar").arg("-czf").arg(&archive).arg("-C").arg(root).arg("bench"));
        let identity = evaluate(
            "from hashlib import md5\nfrom pathlib import Path\ncontents = Path(data).read_bytes()\nresult = {\"ARCHIVE_MD5\": md5(contents).hexdigest(), \"ARCHIVE_BYTES\": len(contents)}",
            json!(archive),
        );
        let prepare = || {
            corpus(
                r#"
    prepare = load_script("prepare-large-cpp-corpus.py")
    suite = data["suite"]
    archive, destination, pinned = (root / name for name in ("bench.tar.gz", "prepared", "pinned.gz"))
    manifest = "MOLD_MANIFEST" if suite == "mold-readme" else "PINNED_MANIFEST"
    argv = ["prepare", "--suite", suite, "--archive", str(archive), "--destination", str(destination)]
    identity = data["identity"]
    with patch.multiple(corpus, **identity), patch.multiple(prepare, **identity), \
         patch.object(corpus, manifest, pinned), patch.object(sys, "argv", argv):
        if not pinned.exists():
            corpus.save_inventory(root / "bench", suite)
            pinned.write_bytes((root / "bench" / corpus.inventory_name(suite)).read_bytes())
        try:
            prepare.main()
            result = [corpus.inventory(root / "bench", suite), corpus.inventory(destination / "bench", suite)]
        except RuntimeError as error:
            result = [type(error).__name__, str(error)]
"#,
                json!({"root": root, "suite": suite, "identity": identity}),
            )
        };
        let prepared = prepare();
        assert!(prepared[0].is_object(), "{suite}: {prepared}");
        assert_eq!(prepared[0], prepared[1], "{suite}");
        assert!(!root.join("prepared/bench/unrelated").exists());
        fs::write(&archive, b"corrupted").unwrap();
        assert_error(&prepare(), "RuntimeError", "checksum");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn competing_build_is_rejected() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let process = root.join("123");
    fs::create_dir(&process).unwrap();
    fs::write(process.join("stat"), "123 (cargo) R 1 123 123\n").unwrap();
    let check = || {
        corpus(
            r#"
    import bench_host
    with patch.object(bench_host, "Path", return_value=root):
        try:
            bench_host.assert_no_compilers()
            result = None
        except RuntimeError as error:
            result = [type(error).__name__, str(error)]
"#,
            json!({"root": root}),
        )
    };
    fs::write(process.join("comm"), "cargo\n").unwrap();
    assert_error(&check(), "RuntimeError", "compiler interference");
    fs::write(process.join("comm"), "bald\n").unwrap();
    assert_eq!(check(), Value::Null);
}

#[test]
#[ignore = "requires managed Python"]
fn missing_workload_is_rejected() {
    let temp = tempfile::tempdir().unwrap();
    let result = corpus(
        r#"
    try:
        result = corpus.inventory(root)
    except RuntimeError as error:
        result = [type(error).__name__, str(error)]
"#,
        json!({"root": temp.path()}),
    );
    assert_error(&result, "RuntimeError", "missing required");
}
