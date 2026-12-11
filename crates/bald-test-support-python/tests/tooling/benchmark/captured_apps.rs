use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde_json::{Value, json};

use super::super::{evaluate_with_timeout, executable, python, successful};

fn benchmark(code: &str, input: Value) -> Value {
    evaluate_with_timeout(
        &mut python(),
        &format!(
            r#"
import os, shutil
import bench_host
from pathlib import Path
from unittest.mock import patch
bench = load_script("bench-captured-apps.py")
{code}
"#
        ),
        input,
        Duration::from_secs(120),
    )
}

struct Capture<'a> {
    project: &'a str,
    binary: &'a str,
    recorded: u64,
    preserved: bool,
    input_count: usize,
    arguments: &'a [&'a str],
}

impl Capture<'_> {
    fn write(&self, root: &Path, subdir: &str) -> PathBuf {
        let directory = root.join("projects").join(self.project).join("capture").join(subdir);
        fs::create_dir_all(&directory).unwrap();
        let input = directory.join("input.o");
        let output = directory.join(self.binary);
        fs::write(&input, b"object").unwrap();
        fs::write(&output, b"existing captured output").unwrap();
        let mut arguments = vec![json!(input); self.input_count];
        arguments.extend(self.arguments.iter().map(|arg| json!(arg)));
        arguments.extend([json!("-o"), json!(output)]);
        let capture = json!({
            "schema": "bald.compiler-capture",
            "recorded_unix_ns": self.recorded,
            "compiler": "/usr/bin/cc",
            "cwd": directory,
            "arguments": arguments,
            "output": output,
            "link": true,
            "preserved_input_directory": self.preserved.then(|| directory.join("preserved")),
        });
        let record = directory.join(format!("compiler-{}-{}.json", self.binary, self.recorded));
        fs::write(&record, serde_json::to_vec(&capture).unwrap()).unwrap();
        record
    }
}

#[test]
#[ignore = "requires managed Python"]
fn compiler_replay_replaces_the_recorded_linker_and_output() {
    let result = benchmark(
        r#"
command, cwd = bench.compiler_command(
    {"compiler": "/usr/bin/cc", "cwd": "/tmp", "arguments": ["old.o", "-oold", "-B/old", "-fuse-ld", "lld"]},
    Path("/new/linker"), Path("/new/output"))
result = {
    "project": [bench.logical_project_name(name) for name in ["008-pueue", "pueue"]],
    "program": bench.logical_binary_name("pueued-0123456789abcdef"),
    "arguments": bench.REPLAY_COMPILER.replay_arguments(["old.o", "-o", "old", "-B", "/old", "-fuse-ld=lld", "new.o"]),
    "command": command, "cwd": str(cwd),
    "recorded": [str(bench.recorded_output(args, Path("/work"))) for args in
                  [["a.o", "-o", "out"], ["--output=/nonexistent/out", "a.o"]]],
    "rerouted": [bench.reroute_output(args, Path("/new/out")) for args in
                 [["ld", "a.o", "-o", "/old/out"], ["ld", "--output=/old/out", "a.o"]]],
}
"#,
        Value::Null,
    );
    assert_eq!(
        result,
        json!({
            "project": ["pueue", "pueue"], "program": "pueued",
            "arguments": ["old.o", "new.o"],
            "command": ["/usr/bin/cc", "-B/new/linker", "old.o", "-o", "/new/output"], "cwd": "/tmp",
            "recorded": ["/work/out", "/nonexistent/out"],
            "rerouted": [["ld", "a.o", "-o", "/new/out"], ["ld", "--output=/new/out", "a.o"]],
        })
    );
}

#[test]
#[ignore = "requires managed Python"]
fn lto_classification_tracks_the_last_policy_and_keeps_evidence() {
    let cases: &[(&[&str], &str, Option<&str>)] = &[
        (&[], "non-lto", None),
        (&["-fno-fat-lto-objects"], "non-lto", None),
        (&["-flto"], "full-lto", Some("-flto")),
        (&["-flto=full"], "full-lto", Some("-flto=full")),
        (&["-flto=auto"], "full-lto", Some("-flto=auto")),
        (&["-flto=jobserver"], "full-lto", Some("-flto=jobserver")),
        (&["-flto=12"], "full-lto", Some("-flto=12")),
        (&["-flto=thin"], "thin-lto", Some("-flto=thin")),
        (&["-flto=thin", "-fno-lto"], "non-lto", Some("-fno-lto")),
        (&["-fno-lto", "-flto=thin"], "thin-lto", Some("-flto=thin")),
        (&["-flto=future-mode"], "unknown-lto", Some("-flto=future-mode")),
        (&["-flto=0"], "unknown-lto", Some("-flto=0")),
    ];
    let arguments = cases.iter().map(|(args, _, _)| args).collect::<Vec<_>>();
    let result =
        benchmark("result = [bench.classify_lto({'arguments': arguments}) for arguments in data]", json!(arguments));
    for ((flags, stratum, policy), result) in cases.iter().zip(result.as_array().unwrap()) {
        assert_eq!(result["stratum"], *stratum, "{flags:?}");
        assert_eq!(result["policy_argument"], json!(policy), "{flags:?}");
        let evidence = flags
            .iter()
            .filter(|flag| matches!(**flag, "-flto" | "-fno-lto") || flag.starts_with("-flto="))
            .collect::<Vec<_>>();
        assert_eq!(result["evidence"], json!(evidence), "{flags:?}");
    }
    let environment = benchmark(
        r#"
with patch.dict(os.environ, data):
    env = bench.controlled_environment()
result = {key: env[key] for key in [*data, "BALD_CACHE"] if key in env}
"#,
        json!({"MAKEFLAGS": "--jobserver-auth=3,4", "BALD_THREADS": "7", "MIMALLOC_PURGE_DELAY": "0"}),
    );
    assert_eq!(environment, json!({"BALD_CACHE": "0"}));
}

#[test]
#[ignore = "requires managed Python"]
fn discovery_prefers_preserved_captures_and_keeps_distinct_lto_workloads() {
    let temp = tempfile::tempdir().unwrap();
    let first = temp.path().join("first");
    let second = temp.path().join("second");
    let third = temp.path().join("third");
    let list = temp.path().join("capture-roots.txt");
    fs::write(&list, format!("# durable corpus populations\n{}\nsecond\n{}\n\n", first.display(), first.display()))
        .unwrap();
    let complete = Capture {
        project: "example",
        binary: "example-fedcba9876543210",
        recorded: 10,
        preserved: true,
        input_count: 120,
        arguments: &[],
    };
    let ephemeral = Capture {
        project: "001-example",
        binary: "example-0123456789abcdef",
        recorded: 20,
        preserved: false,
        ..complete
    }
    .write(&first, "");
    let base = complete.write(&second, "");
    let thin = Capture { binary: "example-1111111111111111", recorded: 11, arguments: &["-flto=thin"], ..complete }
        .write(&second, "thin");
    Capture { binary: "example-aaaaaaaaaaaaaaaa", ..complete }.write(&third, "");
    Capture { project: "002-other", binary: "helper", recorded: 30, input_count: 12, ..complete }.write(&first, "");
    Capture { project: "002-other", binary: "ephemeral-sibling", recorded: 40, preserved: false, ..complete }
        .write(&first, "");
    let compile = Capture {
        project: "003-compile-link",
        binary: "compile-link",
        recorded: 50,
        arguments: &["main.cpp"],
        ..complete
    }
    .write(&first, "");
    fs::write(compile.parent().unwrap().join("main.cpp"), "int main() { return 0; }\n").unwrap();

    let result = benchmark(
        r#"
first, second, third, roots_file = map(Path, data)
keys = ["capture_path", "capture_root", "direct_file_count", "direct_input_bytes",
        "lto_mode", "lto_stratum", "lto_evidence"]
rows = bench.discover_many([first, second])
result = {
    "roots": [[str(path) for path in bench.capture_roots(initial, [roots_file])] for initial in [[], [second]]],
    "workloads": [[row["project_id"], bench.logical_binary_name(row["binary"]), row["lto_stratum"]] for row in rows],
    "records": [{key: row[key] for key in keys} for row in rows[:2]],
    "tie": bench.discover_many([second, third])[0]["capture_path"],
}
"#,
        json!([first, second, third, list]),
    );
    assert_eq!(
        result["roots"],
        json!([
            [first.canonicalize().unwrap(), second.canonicalize().unwrap()],
            [second.canonicalize().unwrap(), first.canonicalize().unwrap()]
        ])
    );
    assert_eq!(
        result["workloads"],
        json!([["example", "example", "non-lto"], ["example", "example", "thin-lto"], ["other", "helper", "non-lto"]])
    );
    assert_eq!(
        result["records"][0],
        json!({
            "capture_path": base, "capture_root": second.canonicalize().unwrap(), "direct_file_count": 120,
            "direct_input_bytes": 720, "lto_mode": null, "lto_stratum": "non-lto", "lto_evidence": [],
        })
    );
    assert_ne!(result["records"][0]["capture_path"], json!(ephemeral));
    assert_eq!(result["records"][1]["capture_path"], json!(thin));
    assert_eq!(result["records"][1]["lto_mode"], "-flto=thin");
    assert_eq!(result["records"][1]["lto_evidence"], json!(["-flto=thin"]));
    assert_eq!(result["tie"], json!(base));
}

#[test]
#[ignore = "requires managed Python"]
fn exclusions_distinguish_wild_export_and_lto_limitations_from_bald_comparisons() {
    let temp = tempfile::tempdir().unwrap();
    let record = Capture {
        project: "exporting-app",
        binary: "exporting-app",
        recorded: 60,
        preserved: true,
        input_count: 120,
        arguments: &[],
    }
    .write(temp.path(), "");
    let result = benchmark(
        r#"
root, cases = data
workload, = bench.discover(Path(root))
command = workload["capture"]["arguments"]
bald = {"name_a": "old Bald", "linker_a": Path("/tmp/old-bald"), "name_b": "new Bald", "linker_b": Path("/tmp/new-bald")}
named = {**bald, "name_a": "PGO Wild", "linker_a": Path("/tmp/linker-a")}
driver = {**bald, "name_a": "A", "linker_a": Path("/tmp/wild-pgo-driver")}
result = []
for flags, arm in cases:
    workload["capture"]["arguments"] = command + flags
    reason = bench.comparison_exclusion(workload, **{"named": named, "driver": driver, "bald": bald}[arm])
    result.append([reason, bench.exclusion_record(workload, reason) if reason else None])
"#,
        json!([
            temp.path(),
            [
                (vec!["-rdynamic"], "named"),
                (vec!["-rdynamic"], "bald"),
                (vec!["-Wl,-E,--gc-sections"], "driver"),
                (Vec::<&str>::new(), "driver"),
                (vec!["-Wl,--dynamic-list=/tmp/ps.list"], "driver"),
                (vec!["-Wl,--dynamic-list=/tmp/ps.list", "-flto=auto"], "driver"),
                (vec!["-Wl,--dynamic-list=/tmp/ps.list", "-flto=auto"], "bald"),
                (vec!["-Wl,--export-dynamic-symbol=ps_getpid", "-flto"], "driver"),
            ]
        ]),
    );
    for index in [1, 3, 4, 6] {
        assert_eq!(result[index], json!([null, null]));
    }
    for (index, cause) in [(0, "export-dynamic"), (2, "export-dynamic"), (5, "dynamic-list"), (7, "dynamic-list")] {
        assert!(result[index][0].as_str().unwrap().contains(cause), "{}", result[index]);
        assert_eq!(result[index][1]["capture_path"], json!(record));
    }
}

#[test]
#[ignore = "requires managed Python, a C compiler, and an ELF linker"]
fn actual_compiler_probe_captures_inputs_and_replays_the_direct_linker_command() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let source = root.join("main.c");
    fs::write(&source, "int main(void) { return 0; }\n").unwrap();
    let object = root.join("main.o");
    let target: &[&str] = if cfg!(target_os = "macos") { &["--target=x86_64-linux-gnu", "-nostdlib"] } else { &[] };
    successful(Command::new("cc").args(target).arg("-c").arg(source).arg("-o").arg(&object));

    let driver = root.join("driver");
    fs::create_dir(&driver).unwrap();
    if cfg!(target_os = "macos") {
        executable(&driver.join("ld"), "#!/bin/sh\nexec ld.lld \"$@\"\n");
    } else {
        symlink("/usr/bin/ld", driver.join("ld")).unwrap();
    }
    let trace_tools = root.join("trace-tools");
    fs::create_dir(&trace_tools).unwrap();
    executable(
        &trace_tools.join("strace"),
        r#"#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
import os, sys
from pathlib import Path
args = sys.argv[1:]
command = args[args.index("--") + 1:]
opened = [path.resolve() for arg in command if (path := Path(arg)).is_file()]
trace = Path(args[args.index("-o") + 1])
trace.write_text("".join(f'openat(AT_FDCWD, "{path}", O_RDONLY) = 3<{path}>\n' for path in opened))
os.execve(command[0], command, os.environ)
"#,
    );
    let result = benchmark(
        r#"
root = Path(data["root"])
driver, output = root / "driver", root / "output"
capture = {"compiler": "/usr/bin/cc", "cwd": str(root),
           "arguments": [*data["target"], str(root / "main.o"), "-o", str(root / "captured")]}
fallback = str(root / "trace-tools") + os.pathsep + os.environ.get("PATH", "")
environment = {} if shutil.which("strace") else {"PATH": fallback}
with patch.dict(os.environ, environment):
    invocation, valid, _, diagnostic = bench.probe_invocation(
        driver=driver, capture=capture, output=output, probe_root=root / "probe", timeout=30)
result = {"probe": [valid, diagnostic]}
if valid and invocation is not None:
    result["inputs"] = invocation["input_files"]
    # Cargo supervises this test. The links exercise replay without reporting timings as benchmark data.
    with patch.object(bench_host, "assert_no_compilers"):
        result["measured"] = bench.run_one(invocation=invocation, output=output, timeout=30)
    serialized = bench.serializable({
        "project": "project", "project_id": "project", "binary": "program-0123456789abcdef", "lto_stratum": "non-lto",
        "a_ms": [10., 20., 40.], "b_ms": [20., 40., 80.], "a_output_bytes": [1, 1, 1], "b_output_bytes": [1, 1, 1],
        "errors": [], "_invocation_a": invocation, "_invocation_b": invocation})
    result["serialized"] = serialized
    cached_output = root / "cached-output"
    cached = bench.cached_invocation(serialized["a_invocation"], driver=driver, output=cached_output)
    result["linker"] = cached["command"][0]
    result["output"] = str(bench.recorded_output(cached["command"], cached["cwd"]))
    with patch.object(bench_host, "assert_no_compilers"):
        result["replayed"] = bench.run_one(invocation=cached, output=cached_output, timeout=30)
"#,
        json!({"root": root, "target": target}),
    );
    assert_eq!(result["probe"][0], true, "{}", result["probe"][1]);
    assert!(result["inputs"].get(object.to_str().unwrap()).is_some(), "{}", result["inputs"]);
    for key in ["measured", "replayed"] {
        let run = &result[key];
        assert_eq!(run[1], true, "{}", run[3]);
        assert!(run[0].as_f64().unwrap() > 0.0);
        assert!(run[2].as_u64().unwrap() > 0);
    }
    let serialized = &result["serialized"];
    assert_eq!(serialized["paired_b_over_a"], 2.0);
    assert_eq!(serialized["paired_b_over_a_ci95"], json!([2.0, 2.0]));
    assert_eq!(serialized["a_invocation"]["input_manifest_sha256"].as_str().unwrap().len(), 64);
    assert_eq!(result["linker"], json!(driver.join("ld").canonicalize().unwrap()));
    assert_eq!(result["output"], json!(root.join("cached-output")));
}

#[test]
#[ignore = "requires managed Python"]
fn report_aggregates_within_lto_strata_and_keeps_empty_strata() {
    let result = benchmark(
        r#"
rows = [
    {"project_id": name, "binary": name, "lto_stratum": stratum,
     "a_ms": times, "b_ms": [ratio * time for time in times], "paired_b_over_a": ratio}
    for name, stratum, ratio, times in data]
strata = bench.summarize_lto_strata(rows)
result = [list(strata), strata, bench.report_summary(rows[:1], excluded=3, unavailable=0)]
"#,
        json!([
            ("project", "non-lto", 2.0, [10, 20, 40]),
            ("thin-project", "thin-lto", 0.5, [8, 8, 8]),
            ("full-project", "full-lto", 2.0, [5, 5, 5]),
        ]),
    );
    assert_eq!(result[0], json!(["non-lto", "thin-lto", "full-lto", "unknown-lto"]));
    assert_eq!(result[1]["non-lto"]["b_over_a_geomean"], 2.0);
    assert_eq!(result[1]["thin-lto"]["b_over_a_geomean"], 0.5);
    assert_eq!(result[1]["thin-lto"]["b_wins"], 1);
    assert_eq!(result[1]["full-lto"]["b_over_a_geomean"], 2.0);
    assert_eq!(result[1]["unknown-lto"]["candidates"], 0);
    assert_eq!(result[1]["unknown-lto"]["b_over_a_geomean"], Value::Null);
    let summary = &result[2];
    assert_eq!(summary["candidates"], 1);
    assert_eq!(summary["excluded"], 3);
    assert_eq!(summary["aggregate_policy"], "no cross-LTO-stratum latency aggregate");
    for field in ["b_over_a_geomean", "b_over_a_geomean_ci95", "b_over_a_median", "b_wins"] {
        assert!(summary.get(field).is_none(), "{field}");
    }
}
