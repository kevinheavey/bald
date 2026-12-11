use std::fs;

use serde_json::json;

use super::super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn riscv_benchmarks_disable_forking_and_preserve_thread_options() {
    let result = evaluate(
        r#"bench = load_script("bench-riscv.py", "riscv_bench")
def check(arms, cases=()):
    try:
        bench.require_no_fork(arms, cases)
    except ValueError as e:
        return str(e)
arms = {name: [name, "--no-fork"] for name in ("bald", "before", "wild", "mold")}
arms["lld"] = ["lld"]
guard = [check(arms)]
for name in ("bald", "before", "wild", "mold"):
    guard += [check(dict(arms, **{name: command})) for command in ([name], [name, "--no-fork", "--fork"])]
guard += [check(dict(arms, bald=["bald", "--fork", "--no-fork"])),
          check(arms, [{"arguments": ["--fork"]}]), check(dict(arms, **{"wild-pgo": ["wild-pgo"]}))]
environment = data
automatic = bench.thread_environment(environment, 0)
options = ("--threads={threads}", "--thread-count={threads}")
commands = [["wild", "--no-fork", option, "-m", "elf64lriscv"] for option in options]
result = [guard, automatic, environment, bench.thread_environment(automatic, 48),
          [[bench.thread_command(command, width) for width in (0, 96)] for command in commands]]"#,
        json!({"LC_ALL": "C", "BALD_THREADS": "96", "RAYON_NUM_THREADS": "96"}),
    );
    let checks = result[0].as_array().unwrap();
    assert_eq!(checks.len(), 12);
    for (index, check) in checks.iter().enumerate() {
        if [0, 9].contains(&index) {
            assert!(check.is_null(), "{check}");
        } else {
            assert!(check.as_str().unwrap().contains("disable forking"), "{check}");
        }
    }
    assert_eq!(result[1], json!({"LC_ALL": "C"}));
    assert_eq!(result[2]["BALD_THREADS"], "96");
    assert_eq!(result[3]["BALD_THREADS"], "48");
    assert_eq!(result[3]["RAYON_NUM_THREADS"], "48");
    for (i, flag) in ["--threads=96", "--thread-count=96"].into_iter().enumerate() {
        assert_eq!(result[4][i][0], json!(["wild", "--no-fork", "-m", "elf64lriscv"]));
        assert!(result[4][i][1].as_array().unwrap().iter().any(|argument| argument == flag));
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn riscv_campaign_runs_both_passes_through_the_measurement_api() {
    let temporary = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"from pathlib import Path
from contextlib import ExitStack, redirect_stdout
from unittest.mock import patch
bench = load_script("bench-riscv.py", "riscv_bench")
root = Path(data)
manifest, arms = root/"manifest.json", root/"arms.json"
manifest.write_text(json.dumps(dict(schema="bald.riscv.performance", threads=[1, 8, 16],
    cases=[dict(name=name, arguments=[]) for name in bench.REQUIRED_CASES], runtime=["qemu"], generated_files={})))
arms.write_text(json.dumps({name: [name, *([] if name == "lld" else ["--no-fork"])]
                            for name in ("bald", "wild", "mold", "lld")}))
read_text = Path.read_text
def read(path, *args, **kwargs):
    return "performance" if str(path).startswith("/sys/devices/system/cpu/") else read_text(path, *args, **kwargs)
def measurements(commands, output, samples, environment, **kwargs):
    return {name: dict(elapsed_seconds=[1.0]*samples, median_elapsed_seconds=1.0,
        counter_running_percent=[100.0]*samples, output_sha256="output") for name in commands}
with ExitStack() as stack:
    stack.enter_context(patch("sys.argv", ["bench-riscv", "--manifest", str(manifest),
        "--arms", str(arms), "--directory", str(root/"campaign"), "--threads", "1"]))
    stack.enter_context(redirect_stdout(sys.stderr))
    stack.enter_context(patch.object(Path, "read_text", read))
    stack.enter_context(patch.object(bench.os, "sched_getaffinity", return_value={0}, create=True))
    stack.enter_context(patch.object(bench.shutil, "which", return_value="/tool"))
    stack.enter_context(patch.object(bench.bench_manifest, "linux_host_controls", return_value={}))
    stack.enter_context(patch.object(bench.bench_manifest, "file_identities", return_value={}))
    stack.enter_context(patch.object(bench.bench_manifest, "trace_command_inputs", return_value=(0, "", [])))
    stack.enter_context(patch.object(bench, "preflight", return_value=dict(status="passed", output_sha256="output")))
    stack.enter_context(patch.object(bench.subprocess, "run"))
    measure = stack.enter_context(patch.object(bench, "measure", autospec=True, side_effect=measurements))
    bench.main()
report = json.loads((root/"campaign/report.json").read_text())
result = [measure.call_count, len(bench.REQUIRED_CASES), report["status"], [p["samples"] for p in report["passes"].values()]]"#,
        json!(temporary.path()),
    );
    let required = result[1].as_u64().unwrap();
    assert!(required > 0);
    assert_eq!(result[0], 2 * required);
    assert_eq!(result[2], "completed");
    assert_eq!(result[3], json!([12, 24]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn riscv_preparation_preserves_endpoints_and_rejects_mismatched_workloads() {
    let temporary = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"from pathlib import Path
from types import SimpleNamespace
from contextlib import redirect_stdout
from unittest.mock import patch
bench = load_script("bench-riscv.py", "riscv_bench")
prepare = load_script("prepare-riscv-benchmarks.py", "riscv_prepare")
directory = Path(data)/"corpus"
with patch.object(prepare, "compile_source", return_value=Path("/fixture.o")), \
     patch.object(prepare, "driver_arguments", return_value=["/fixture.o"]), \
     patch.object(prepare, "run", return_value=SimpleNamespace(stdout="test tool\n")), redirect_stdout(sys.stderr):
    prepare.prepare(directory)
cases = json.loads((directory/"manifest.json").read_text())["cases"]
def error(candidate):
    try:
        bench.require_cases(candidate)
    except ValueError as e:
        return str(e)
required = [{"name": name} for name in bench.REQUIRED_CASES]
result = [[case["name"] for case in cases],
    [error(candidate) for candidate in (cases, required, cases+[{"name": "gp-pairs-4096"}], required[:-1],
                                       required[:-1]+[required[0]], required[:-1]+[{"name": "substitute"}])]]"#,
        json!(temporary.path()),
    );
    let names: Vec<String> = serde_json::from_value(result[0].clone()).unwrap();
    assert_eq!(names.len(), 18);
    for workload in ["gp-pairs-512", "gp-pairs-16384", "gp-pairs-no-relax", "gp-pairs-no-relax-gp", "archive-256-25pct"]
    {
        assert!(names.iter().any(|name| name == workload), "{workload}: {names:?}");
    }
    assert!(!names.iter().any(|name| name == "gp-pairs-4096"));
    assert!(result[1][0].is_null() && result[1][1].is_null(), "{}", result[1]);
    let errors = result[1].as_array().unwrap();
    assert_eq!(errors.len(), 6);
    assert!(errors[2..].iter().all(|error| error.as_str().unwrap().contains("workloads")));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn riscv_preflight_rejects_old_wrong_architecture_and_nonworking_outputs() {
    let temporary = tempfile::tempdir().unwrap();
    let output = temporary.path().join("out");
    fs::write(&output, b"previous valid output").unwrap();
    let elf = |machine| {
        let mut bytes = b"\x7fELF\x02".to_vec();
        bytes.extend([0; 13]);
        bytes.extend([machine, 0]);
        bytes
    };
    let result = evaluate(
        r#"from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
bench = load_script("bench-riscv.py", "riscv_bench")
output, wrong, correct = data
output = Path(output)
with patch.object(bench.subprocess, "run", return_value=SimpleNamespace(returncode=1, stderr="bad input")):
    failed = bench.preflight(["linker"], output, ["qemu"], {})
stale = output.exists()
def run(command, **kwargs):
    if command[0] == "linker":
        output.write_bytes(bytes(header))
        return SimpleNamespace(returncode=0, stderr="")
    return SimpleNamespace(returncode=1, stdout="", stderr="wrong result")
results = []
for header in [wrong, correct]:
    with patch.object(bench.subprocess, "run", side_effect=run) as process:
        sample = bench.preflight(["linker"], output, ["qemu"], {})
    results.append([sample["status"], process.call_count])
result = [failed["status"], stale, *results]"#,
        json!([output, elf(0x3e), elf(0xf3)]),
    );
    assert_eq!(result, json!(["link-failed", false, ["invalid-output", 1], ["runtime-failed", 2]]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn riscv_win_requires_agreement_across_both_passes_and_an_available_competitor() {
    let result = evaluate(
        r#"bench = load_script("bench-riscv.py", "riscv_bench")
def value(t):
    return dict(elapsed_seconds=[t]*12, median_elapsed_seconds=t)
def stage(t):
    return dict(cells=[dict(case="example", threads=16, results={"bald": value(t), "wild": value(1)})])
result = [[r["classification"] for r in bench.summarize({"primary": stage(.5), "confirmation": stage(t)},
                                                       ["bald", "wild", "mold"])] for t in data]"#,
        json!([2, 0.6]),
    );
    assert_eq!(result, json!([["inconclusive", "unavailable"], ["win", "unavailable"]]));
}
