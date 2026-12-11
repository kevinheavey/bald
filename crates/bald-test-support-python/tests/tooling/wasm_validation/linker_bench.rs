use std::fs;

use serde_json::{Value, json};

use super::super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn warmup_removes_old_outputs_and_uses_the_arm_environment() {
    let temporary = tempfile::tempdir().unwrap();
    let path = temporary.path().join("out.wasm");
    fs::write(&path, b"previous arm").unwrap();
    let result = evaluate(
        r#"import subprocess
from pathlib import Path
from unittest.mock import patch
bench = load_script("bench-wasm-linkers.py")
output, env = Path(data[0]), data[1]
calls = []
def run(command, **kwargs):
    calls.append([command, kwargs["env"], kwargs["check"], output.exists()])
    output.write_bytes(b"warmup")
with patch.object(bench.subprocess, "run", side_effect=run):
    bench.warmup(["selected-linker"], output, env, 0)
    old, before = output.read_text(), len(calls)
    bench.warmup(["selected-linker"], output, env, 2)
with patch.object(bench.subprocess, "run", side_effect=subprocess.CalledProcessError(1, ["bad"])):
    try:
        bench.warmup(["bad"], output, env, 1)
    except subprocess.CalledProcessError as e:
        error = type(e).__name__
    else:
        error = None
result = {"old": old, "before": before, "calls": calls, "error": error}"#,
        json!([path, {"ARM": "selected"}]),
    );
    assert_eq!(result["old"], "previous arm");
    assert_eq!(result["before"], 0);
    assert_eq!(result["error"], "CalledProcessError");
    let call = json!([["selected-linker"], {"ARM": "selected"}, true, false]);
    assert_eq!(result["calls"], json!([call, call]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn expands_explicit_thread_counts_and_omits_automatic_counts() {
    let result = evaluate(
        r#"bench = load_script("bench-wasm-linkers.py")
result = [bench.expand(args, "/out", threads) for args, threads in data]"#,
        json!([
            [["tool", "--threads={threads}", "-o", "{output}"], 8],
            [["tool", "--threads={threads}", "-o", "{output}"], 0],
            [["wild", "--thread-count={threads}"], 0],
            [["wild", "--thread-count={threads}"], 96],
        ]),
    );
    assert_eq!(
        result,
        json!([["tool", "--threads=8", "-o", "/out"], ["tool", "-o", "/out"], ["wild"], ["wild", "--thread-count=96"]])
    );
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn preflight_checks_output_policy_and_requires_matching_runtime() {
    let temporary = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"from pathlib import Path
from unittest.mock import patch
bench = load_script("bench-wasm-linkers.py")
output = Path(data)
ok = {"returncode": 0, "stdout": "", "stderr": ""}
bad = dict(ok, returncode=1, stderr="unsupported")
sections = dict(ok, stdout="Segment { Size: 4 } Segment { Size: 8 }")
def run(replies, **kwargs):
    answers = iter(replies)
    def execute(*args, **options):
        output.write_bytes(b"validated fixture")
        return next(answers)
    with patch.object(bench, "checked_run", side_effect=execute):
        return bench.preflight(["linker"], [{"command": ["runtime"], "stdout": "42\n"}],
                               output, 2, {}, Path("readobj"), **kwargs)
failures = [run([bad]), run([ok, dict(ok, stdout="Name: .debug_info")]),
            run([ok, sections], max_data_segments=1), run([ok, sections], debug_policy="require"),
            run([ok, sections, dict(ok, stdout="41\n")]), run([ok, sections, bad])]
passed = run([ok, dict(ok, stdout="Segment { Size: 4 }"), dict(ok, stdout="42\n")])
result = [[r["status"] for r in failures], passed, bench.digest(output)]"#,
        json!(temporary.path().join("out.wasm")),
    );
    assert_eq!(
        result[0],
        json!([
            "link-failed",
            "output-policy-failed",
            "output-policy-failed",
            "output-policy-failed",
            "runtime-failed",
            "runtime-failed"
        ])
    );
    assert_eq!(result[1]["status"], "passed");
    assert_eq!(result[1]["output_sha256"], result[2]);
    assert!(result[2].as_str().is_some_and(|sha| sha.len() == 64));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn changed_input_and_timeout_cannot_qualify() {
    let temporary = tempfile::tempdir().unwrap();
    let input = temporary.path().join("input");
    fs::write(&input, b"original").unwrap();
    let result = evaluate(
        r#"from pathlib import Path
from unittest.mock import patch
from subprocess import TimeoutExpired
bench = load_script("bench-wasm-linkers.py")
path = Path(data)
saved = {str(path): bench.digest(path)}
bench.verify_files(saved)
path.write_bytes(b"changed")
try:
    bench.verify_files(saved)
except RuntimeError as e:
    error = str(e)
else:
    error = None
with patch.object(bench.subprocess, "run", side_effect=TimeoutExpired(["tool"], 120)):
    timeout = bench.checked_run(["tool"], {})
result = [error, timeout]"#,
        json!(input),
    );
    assert!(result[0].as_str().unwrap().contains("input or tool changed"));
    assert_eq!(result[1]["returncode"], Value::Null);
    assert!(result[1]["stderr"].as_str().unwrap().contains("timeout"));
}
