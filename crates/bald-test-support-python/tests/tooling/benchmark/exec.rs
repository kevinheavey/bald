use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::super::{evaluate, executable};

fn bench_exec(body: &str, input: Value) -> Value {
    evaluate(
        &format!(
            r#"
import os, subprocess, time
from pathlib import Path
from unittest.mock import patch
import bench_exec as bench
{body}
"#
        ),
        input,
    )
}

#[test]
#[ignore = "requires managed Python and POSIX fork"]
fn child_waits_until_released_and_preserves_environment_and_directory() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let command = root.join("write-result");
    executable(&command, "#!/bin/sh\nprintf '%s' \"$PROBE\" > result\n");
    let result = bench_exec(
        r#"
root = Path(data["root"])
pid, go = bench.blocked_linker([data["command"]], root, dict(os.environ, PROBE="ready"), root)
try:
    result = [pid, (root / "cgroup.procs").read_text(), (root / "result").exists()]
finally:
    os.write(go, b"G")
    os.close(go)
    _, status = os.waitpid(pid, 0)
result.append(os.waitstatus_to_exitcode(status))
"#,
        json!({"root": root, "command": command}),
    );
    assert_eq!(result[1], result[0].to_string());
    assert_eq!(result[2], false);
    assert_eq!(result[3], 0);
    assert_eq!(fs::read_to_string(root.join("result")).unwrap(), "ready");
}

#[test]
#[ignore = "requires managed Python and POSIX fork"]
fn failed_cgroup_entry_is_reaped_and_reported() {
    let temp = tempfile::tempdir().unwrap();
    let result = bench_exec(
        r#"
root = Path(data)
try:
    bench.blocked_linker(["/usr/bin/true"], root, dict(os.environ), root / "missing")
    result = None
except bench.LauncherError as error:
    result = error.exit_code
"#,
        json!(temp.path()),
    );
    assert_eq!(result, 127);
}

#[test]
#[ignore = "requires managed Python"]
fn darwin_denied_group_probe_checks_ps_and_requires_completion() {
    let result = bench_exec(
        r#"
with patch.object(bench.sys, "platform", "darwin"), patch.object(bench.os, "killpg", side_effect=PermissionError):
    result = []
    for stdout, code in data:
        completed = subprocess.CompletedProcess([], code, stdout, "")
        with patch.object(bench.subprocess, "run", return_value=completed):
            result.append(bench.wait_for_process_group(4321, timeout=0.01))
    with patch.object(bench, "darwin_process_group_exists", side_effect=[True, False]):
        result.append(bench.wait_for_process_group(4321, timeout=1))
"#,
        json!([["  1\n  99\n", 0], ["  1\n 4321\n", 0], ["", 1]]),
    );
    assert_eq!(result, json!([true, false, false, true]));
}

#[test]
#[ignore = "requires managed Python"]
fn linux_proc_distinguishes_live_descendants_zombies_and_unknown_state() {
    for (records, expected) in [
        (vec!["1 (name with ) spaces) Z 1 4321 0"], json!(false)),
        (vec!["1 (exited) Z 1 4321 0", "2 (worker) S 1 4321 0"], json!(true)),
        (vec!["1 (worker) R 1 9876 0"], json!(false)),
        (vec!["invalid stat"], Value::Null),
        (vec![], Value::Null),
    ] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        for (index, record) in records.iter().enumerate() {
            let pid = root.join((index + 1).to_string());
            fs::create_dir(&pid).unwrap();
            fs::write(pid.join("stat"), record).unwrap();
        }
        let result = bench_exec(
            r#"
root = Path(data["root"])
if data["missing"]:
    with patch.object(bench, "Path") as path:
        path.return_value.iterdir.side_effect = PermissionError
        result = bench.linux_process_group_has_work(4321)
else:
    with patch.object(bench, "Path", return_value=root):
        result = bench.linux_process_group_has_work(4321)
"#,
            json!({"root": root, "missing": records.is_empty()}),
        );
        assert_eq!(result, expected, "{records:?}");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn verifies_only_successful_drained_runs_and_always_removes_the_output() {
    let result = bench_exec(
        r#"
result = []
for code, drained, valid in data:
    with patch.object(bench, "run", return_value=(2.5, code, drained, None)), \
         patch.object(bench, "verify_output", return_value=valid) as verify, \
         patch.object(bench, "remove_output") as remove:
        measured = bench.verified_run(["linker"], Path("output"), 17, cwd=Path.cwd(), environment={})
        result.append([measured, verify.called, [[str(arg) for arg in call.args] for call in remove.call_args_list]])
"#,
        json!([[0, true, true], [1, true, true], [0, false, true], [0, true, false]]),
    );
    assert_eq!(
        result,
        json!([
            [[2.5, true], true, [["output"]]],
            [[2.5, false], false, [["output"]]],
            [[2.5, false], false, [["output"]]],
            [[2.5, false], true, [["output"]]],
        ])
    );
}

fn verify_output(path: &Path, codes: Value) -> Value {
    bench_exec(
        r#"
environment = dict(os.environ, FIXTURE_EXIT="17")
result = [bench.verify_output(Path(data["path"]), expected, environment) for expected in data["codes"]]
"#,
        json!({"path": path, "codes": codes}),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn verifies_output_with_exit_status_and_version_probe() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("linked output");
    executable(&path, "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then exit 0; fi\nexit \"$FIXTURE_EXIT\"\n");
    assert_eq!(verify_output(&path, json!([17, 26, "version"])), json!([true, false, true]));
}

#[test]
#[ignore = "requires managed Python"]
fn missing_or_empty_output_fails_verification() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("output");
    assert_eq!(verify_output(&path, json!([0])), json!([false]));
    executable(&path, "");
    assert_eq!(verify_output(&path, json!([0])), json!([false]));
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod timing {
    use super::*;

    fn timing(body: &str, input: Value) -> Option<Value> {
        let result = bench_exec(
            &format!(
                r#"
if hasattr(os, "pidfd_open") or sys.platform == "darwin":
{body}
else:
    result = None
"#
            ),
            input,
        );
        if result.is_null() {
            eprintln!("skipping: benchmark timing: process exit events unavailable");
            return None;
        }
        Some(result)
    }

    #[test]
    #[ignore = "requires managed Python and process exit events"]
    fn reaping_is_outside_reported_time() {
        let Some(result) = timing(
            r#"
    import shutil
    waitpid = os.waitpid
    def delayed_reap(pid, flags):
        if flags == 0:
            time.sleep(0.1)
        return waitpid(pid, flags)
    started = time.perf_counter()
    timings = {}
    with patch.object(bench.os, "waitpid", side_effect=delayed_reap):
        measured = bench.run([shutil.which("true")], cwd=Path.cwd(), environment=dict(os.environ), timings=timings)
    result = [measured, (time.perf_counter() - started) * 1000, timings]
"#,
            Value::Null,
        ) else {
            return;
        };
        let wall = result[0][0].as_f64().unwrap();
        assert_eq!(result[0][1], 0);
        assert_eq!(result[0][2], true);
        assert!(result[1].as_f64().unwrap() - wall > 80.0);
        let post_parent = result[2]["post_parent_ms"].as_f64().unwrap();
        assert!(post_parent > 80.0);
        let completion = result[2]["completion_ms"].as_f64().unwrap();
        assert!((completion - wall - post_parent).abs() < 1e-7);
    }

    #[test]
    #[ignore = "requires managed Python and process exit events"]
    fn completion_waits_for_orphaned_work() {
        let temp = tempfile::tempdir().unwrap();
        let Some(result) = timing(
            r#"
    timings = {}
    measured = bench.run([sys.executable, "-c", data["child"]], cwd=data["root"],
                         environment=dict(os.environ), timings=timings)
    result = [measured, timings]
"#,
            json!({
                "root": temp.path(),
                "child": "import os,time,pathlib; pid=os.fork(); os._exit(0) if pid else None; \
                          time.sleep(.15); pathlib.Path('finished').touch(); os._exit(0)"
            }),
        ) else {
            return;
        };
        assert_eq!(result[0][1], 0);
        assert_eq!(result[0][2], true);
        assert!(temp.path().join("finished").exists());
        assert!(result[1]["post_parent_ms"].as_f64().unwrap() > 100.0);
        assert!(result[1]["completion_ms"].as_f64().unwrap() > result[0][0].as_f64().unwrap());
    }

    fn failed_run(commands: &[&str], timeout: f64) -> Option<Value> {
        timing(
            r#"
    timings = {"completion_ms": -1}
    command = [sys.executable if arg == "{python}" else arg for arg in data["commands"]]
    measured = bench.run(command, cwd=Path.cwd(), environment=dict(os.environ),
                         timeout=data["timeout"], timings=timings)
    result = [measured, timings]
"#,
            json!({"commands": commands, "timeout": timeout}),
        )
    }

    #[test]
    #[ignore = "requires managed Python and process exit events"]
    fn nonzero_status_is_preserved() {
        let Some(result) = failed_run(&["/bin/sh", "-c", "exit 23"], 5.0) else { return };
        assert!(result[0][0].as_f64().unwrap() > 0.0);
        assert_eq!(result[0][1], 23);
        assert_eq!(result[0][2], true);
        assert_eq!(result[1], json!({}));
    }

    #[test]
    #[ignore = "requires managed Python and process exit events"]
    fn timeout_kills_and_drains_the_process() {
        let Some(result) = failed_run(&["{python}", "-c", "import time; time.sleep(5)"], 0.05) else { return };
        assert_ne!(result[0][1], 0);
        assert_eq!(result[0][2], true);
        assert!(result[0][3].as_str().unwrap().contains("timed out"), "{result}");
        assert_eq!(result[1], json!({}));
    }
}
