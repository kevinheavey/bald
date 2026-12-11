use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use super::super::{evaluate, executable, successful};

pub(super) fn scorecard(code: &str, input: Value) -> Value {
    evaluate(
        &format!(
            r#"
import importlib.util
from pathlib import Path
from unittest.mock import patch
import bench_manifest, bench_stats
from contextlib import redirect_stdout
path = Path(bench_manifest.__file__).with_name("bench-scorecard.py")
spec = importlib.util.spec_from_file_location("scorecard_under_test", path)
scorecard = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = scorecard
spec.loader.exec_module(scorecard)
with redirect_stdout(sys.stderr):
{code}
"#
        ),
        input,
    )
}

fn strings(value: &Value) -> Vec<&str> {
    value.as_array().unwrap().iter().map(|entry| entry.as_str().unwrap()).collect()
}

#[test]
#[ignore = "requires managed Python"]
fn scorecard_contract_keeps_four_thread_fresh_link_defaults() {
    let result = scorecard(
        r#"
    import inspect
    result = {"threads": scorecard.HEADLINE_THREADS,
              "command": list(inspect.signature(scorecard.command).parameters),
              "runner": list(inspect.signature(scorecard.Runner.run).parameters),
              "wild": str(scorecard.WILD), "wild_repo": str(scorecard.WILD_REPO),
              "mold": str(scorecard.MOLD), "reference": scorecard.reference_toolchain()}
"#,
        Value::Null,
    );
    assert_eq!(result["threads"], 4);
    assert!(!strings(&result["command"]).contains(&"incremental"));
    let runner = strings(&result["runner"]);
    assert!(
        !runner.contains(&"incremental") && !runner.contains(&"args_override") && !runner.contains(&"out_override")
    );
    let wild = Path::new(result["wild_repo"].as_str().unwrap()).join("target/release/wild");
    assert_eq!(result["wild"], json!(wild));
    let mold = result["mold"].as_str().unwrap();
    assert_eq!(Path::new(mold).file_name().unwrap(), "mold");
    assert!(!mold.to_lowercase().contains("pgo"));
    assert_eq!(result["reference"].as_str().unwrap().matches('.').count(), 2);
}

#[test]
#[ignore = "requires managed Python"]
fn workload_matrix_preserves_held_out_validation_and_explicit_gc_policy() {
    let temp = tempfile::tempdir().unwrap();
    for fixture in [
        "dso-rel/score.expected",
        "archive-density/main01.expected",
        "archive-density/main25.expected",
        "archive-density/main100.expected",
    ] {
        let path = temp.path().join(fixture);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "23\n").unwrap();
    }
    let result = scorecard(
        r#"
    with patch.object(scorecard, "BENCH", Path(data)):
        matrix = {workload.name: workload for workload in scorecard.workload_matrix()}
    names = ["custom-sections", "zed-debug", "bevy-dylib", "mold-debug", "w6-nogc", "w8-gc"]
    result = {name: {"population": matrix[name].population, "verify": matrix[name].verify,
                     "run_with": str(matrix[name].run_with) if matrix[name].run_with is not None else None,
                     "capture_tool": matrix[name].capture_tool, "args": matrix[name].args}
              for name in names}
    result["commands"] = [scorecard.command(linker, matrix["w6-nogc"], Path("/tmp/nogc.out"), 4)
                          for linker in scorecard.LINKERS]
"#,
        json!(temp.path()),
    );
    assert_eq!(result["custom-sections"]["population"], "held-out");
    assert_eq!(result["custom-sections"]["verify"], json!(["exit-sections", 23]));
    assert!(strings(&result["custom-sections"]["args"]).contains(&"--no-gc-sections"));
    for (name, check) in [("zed-debug", "help"), ("bevy-dylib", "bevy-dylib"), ("mold-debug", "version")] {
        let app = &result[name];
        assert_eq!(app["population"], "held-out");
        assert_eq!(app["verify"], json!([check, null]));
        assert_eq!(Path::new(app["run_with"].as_str().unwrap()).parent().unwrap().file_name().unwrap(), name);
        assert!(app["capture_tool"].as_str().unwrap().contains("bench-apps.py"));
    }
    assert_eq!(strings(&result["w6-nogc"]["args"]).last(), Some(&"--no-gc-sections"));
    assert!(!strings(&result["w8-gc"]["args"]).contains(&"--no-gc-sections"));
    for command in result["commands"].as_array().unwrap() {
        let args = strings(command);
        let response = args.iter().position(|arg| arg.starts_with('@')).unwrap();
        let gc = args.iter().position(|flag| *flag == "--no-gc-sections").unwrap();
        assert!(gc > response);
    }
}

#[test]
#[ignore = "requires managed Python"]
fn reads_regular_and_extended_elf_section_counts() {
    let temp = tempfile::tempdir().unwrap();
    let normal = temp.path().join("normal.elf");
    let extended = temp.path().join("extended.elf");
    let mut header = vec![0u8; 64];
    header[..6].copy_from_slice(b"\x7fELF\x02\x01");
    header[60..62].copy_from_slice(&17u16.to_le_bytes());
    fs::write(&normal, &header).unwrap();
    header[60..62].fill(0);
    header[40..48].copy_from_slice(&64u64.to_le_bytes());
    header.resize(96, 0);
    header.extend(65540u64.to_le_bytes());
    fs::write(&extended, &header).unwrap();
    let counts =
        scorecard("    result = [scorecard.elf_section_count(Path(path)) for path in data]", json!([normal, extended]));
    assert_eq!(counts, json!([17, 65540]));
}

#[test]
#[ignore = "requires managed Python"]
fn cold_environment_excludes_ambient_linker_and_jobserver_settings() {
    let inherited = json!({
        "MAKEFLAGS": "--jobserver-auth=3,4", "CARGO_MAKEFLAGS": "--jobserver-auth=5,6",
        "BALD_CACHE": "1", "BALD_THREADS": "7", "WILD_THREADS": "9", "RELD_ENGINE": "lld",
        "MIMALLOC_PURGE_DELAY": "0", "LD_PRELOAD": "/does/not/exist.so",
    });
    let result = scorecard(
        r#"
    import os
    with patch.dict(os.environ, data):
        environment = scorecard.bench_env.cold_link_environment()
        result = [{key: environment[key] for key in data if key in environment},
                  scorecard.filesystem_type(Path("/tmp")) if sys.platform.startswith("linux") else None]
"#,
        inherited,
    );
    assert_eq!(result[0], json!({"BALD_CACHE": "0"}));
    if cfg!(target_os = "linux") {
        assert!(!result[1].as_str().unwrap().is_empty());
    }
}

#[test]
#[ignore = "requires managed Python and writable process accounting cgroups"]
fn cgroup_accounting_excludes_launch_teardown_and_waits_for_descendants() {
    let result = scorecard(
        r#"
    import os, tempfile
    def probe():
        try:
            parent = scorecard.parent_cgroup()
            cgroup = parent / f"bscore-test-{os.getpid()}"
            cgroup.mkdir()
        except (OSError, SystemExit) as error:
            return {"unavailable": str(error)}
        def cleanup(group):
            kill = group / "cgroup.kill"
            if (group / "cgroup.procs").read_text().strip() and kill.exists():
                kill.write_text("1")
                scorecard.bench_manifest.drain_cgroup(group)
            scorecard.remove_cgroup(group)
        def run(argv, group):
            with tempfile.TemporaryFile() as error_file:
                return scorecard.Runner.fork_exec(argv, Path("/"), scorecard.bench_env.cold_link_environment(),
                                                  group, error_file.fileno())
        try:
            short = run(["/bin/sleep", "0.02"], cgroup)
            payload = bytearray(data)
            for offset in range(0, len(payload), 4096):
                payload[offset] = 1
            ready_rss, members = [], []
            write = os.write
            def observe_release(fd, message):
                if message in (b"G", b"G\n"):
                    pids = (cgroup / "cgroup.procs").read_text().split()
                    members.append(len(pids))
                    if len(pids) == 1:
                        lines = Path(f"/proc/{pids[0]}/status").read_text().splitlines()
                        resident = next(line for line in lines if line.startswith("VmRSS:"))
                        ready_rss.append(int(resident.split()[1]) * 1024)
                return write(fd, message)
            with patch.object(scorecard.os, "write", observe_release):
                large = run(["/bin/sleep", "0.02"], cgroup)
            descendant = parent / f"bscore-test-descendant-{os.getpid()}"
            descendant.mkdir()
            try:
                orphan = run([sys.executable, "-c",
                             "import os,time; pid=os.fork(); time.sleep(0.04) if pid==0 else None; os._exit(0)"],
                             descendant)
            finally:
                cleanup(descendant)
            return {"short": short, "large": large, "orphan": orphan,
                    "ready_rss": ready_rss, "members": members, "payload": payload[0]}
        finally:
            cleanup(cgroup)
    result = probe()
"#,
        json!(64 << 20),
    );
    if let Some(reason) = result.get("unavailable") {
        eprintln!("skipping: real cgroup accounting checks unavailable ({reason})");
        return;
    }
    let short = &result["short"];
    let wall = short[1].as_f64().unwrap();
    assert_eq!(short[0], 0);
    assert_eq!(short[3], true);
    assert!((10.0..1000.0).contains(&wall));
    assert!(short[2].as_f64().unwrap() >= wall);
    assert!((1..8 * 1024 * 1024).contains(&short[7].as_u64().unwrap()));
    assert!(short[4].as_u64().unwrap() < 20_000);
    if let Some(start) = short[8].as_u64() {
        assert!(short[9].as_u64().unwrap() >= start);
    }

    assert_eq!(result["payload"], 1);
    assert_eq!(result["large"][0], 0);
    assert_eq!(result["large"][3], true);
    assert_eq!(result["members"], json!([1]));
    let rss = result["ready_rss"].as_array().unwrap();
    assert_eq!(rss.len(), 1);
    assert!((1..8 * 1024 * 1024).contains(&rss[0].as_u64().unwrap()));

    let orphan = &result["orphan"];
    assert_eq!(orphan[0], 0);
    assert_eq!(orphan[3], true);
    assert!(orphan[2].as_f64().unwrap() >= orphan[1].as_f64().unwrap() + 15.0);
}

#[test]
#[ignore = "requires managed Python"]
fn ratio_statistics_and_scheduling_preserve_balanced_comparisons() {
    let result = scorecard(
        r#"
    left, right, arms = data
    first = bench_stats.paired_ratio(left, right, "exact", bootstraps=200)
    reverse = bench_stats.paired_ratio(right, left, "reverse", bootstraps=200)
    aggregate = bench_stats.aggregate_paired_ratio([(left, right)], "aggregate-exact", bootstraps=200)
    pairs = [bench_stats.balanced_pair_orders(15, "orders") for _ in range(2)]
    sizes = [bench_stats.balanced_arm_orders(arms, n, "sizes") for n in range(1, 20)]
    orders = [bench_stats.balanced_arm_orders(arms, 15, "arm-orders") for _ in range(2)]
    result = [first, reverse, aggregate, pairs, sizes, orders]
"#,
        json!([[10.0, 20.0, 40.0], [20.0, 40.0, 80.0], ["bald", "wild", "mold"]]),
    );
    assert_eq!(result[0], json!([2.0, 2.0, 2.0]));
    assert!((result[1][0].as_f64().unwrap() - 0.5).abs() < f64::EPSILON);
    assert_eq!(result[2], json!([2.0, 2.0, 2.0]));
    assert_eq!(result[3][0], result[3][1]);
    let pairs = strings(&result[3][0]);
    let ab = pairs.iter().filter(|pair| **pair == "AB").count();
    let ba = pairs.iter().filter(|pair| **pair == "BA").count();
    assert_eq!(ab.abs_diff(ba), 1);
    let arms = BTreeSet::from(["bald", "mold", "wild"]);
    for (index, schedule) in result[4].as_array().unwrap().iter().enumerate() {
        let schedule = schedule.as_array().unwrap();
        assert_eq!(schedule.len(), index + 1);
        for order in schedule {
            assert_eq!(strings(order).into_iter().collect::<BTreeSet<_>>(), arms);
        }
    }
    assert_eq!(result[5][0], result[5][1]);
    let orders: Vec<_> = result[5][0].as_array().unwrap().iter().map(strings).collect();
    for order in &orders {
        assert_eq!(order.iter().copied().collect::<BTreeSet<_>>(), arms);
    }
    for position in 0..arms.len() {
        let mut counts = BTreeMap::new();
        for order in &orders {
            *counts.entry(order[position]).or_insert(0usize) += 1;
        }
        assert_eq!(counts.len(), arms.len());
        assert!(counts.values().max().unwrap() - counts.values().min().unwrap() <= 1);
    }
    for (index, left) in arms.iter().enumerate() {
        for right in arms.iter().skip(index + 1) {
            let left_first = orders
                .iter()
                .filter(|order| order.iter().position(|arm| arm == left) < order.iter().position(|arm| arm == right))
                .count();
            assert!(left_first.abs_diff(orders.len() - left_first) <= 1);
        }
    }
}

#[test]
#[ignore = "requires managed Python"]
fn command_variants_and_clear_cell_early_stop_are_reported() {
    let result = scorecard(
        r#"
    workload = scorecard.Workload("command-test", "test", Path("/tmp"), ("input.o",), ("exit", 0), True)
    command = [scorecard.command(linker, workload, Path(f"/tmp/{linker}.out"), 4, **({"no_fork": True} if linker == "mold" else {}))
               for linker in ["wild", "bald", "mold"]]
    class FakeRunner:
        def run(self, linker, *args, **kwargs):
            wall = data[linker]
            return scorecard.Sample(wall, wall, wall, wall, 0., wall, None, None, 1.)
    with patch.object(scorecard.bench_host, "wait_for_quiet_host", return_value=0.):
        cell = scorecard.benchmark_cell(FakeRunner(), workload, 3, None, "test")
        fixed = scorecard.benchmark_cell(FakeRunner(), workload, 3, scorecard.HEADLINE_THREADS, "headline")
        clear = scorecard.benchmark_cell(FakeRunner(), workload, scorecard.HEADLINE_ROUNDS, scorecard.HEADLINE_THREADS, "clear")
    result = [command, cell, scorecard.aggregate_speedup([cell], "test", "mold"), fixed, clear,
              scorecard.HEADLINE_ROUNDS, scorecard.LINKERS, str(scorecard.MOLD)]
"#,
        json!({"bald": 10.0, "wild": 20.0, "mold": 40.0}),
    );
    assert!(strings(&result[0][0]).contains(&"--thread-count=4"));
    assert!(!strings(&result[0][1]).contains(&"--incremental"));
    assert_eq!(&result[0][2].as_array().unwrap()[..3], &[result[7].clone(), json!("--no-fork"), json!("--threads=4")]);
    assert_eq!(result[1]["comparisons"]["wild"]["speedup_over_bald"], 2.0);
    assert_eq!(result[1]["comparisons"]["mold"]["speedup_over_bald"], 4.0);
    assert!((result[2]["geomean_over_bald"].as_f64().unwrap() - 4.0).abs() < 1e-12);
    assert_eq!(result[3]["threads"], 4);
    let clear = &result[4];
    assert_eq!(clear["rounds"], 4);
    assert_eq!(clear["max_rounds"], result[5]);
    let arms: BTreeSet<_> = strings(&result[6]).into_iter().collect();
    let mut first = BTreeSet::new();
    for schedule in clear["arm_orders"].as_array().unwrap() {
        let order = strings(schedule);
        first.insert(order[0]);
        assert_eq!(order.into_iter().collect::<BTreeSet<_>>(), arms);
    }
    assert_eq!(first, arms);
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires managed Python and strace"]
fn command_input_trace_records_existing_files() {
    let temp = tempfile::tempdir().unwrap();
    let result = scorecard(
        r#"
    rc, diagnostic, files = bench_manifest.trace_command_inputs(
        ["/usr/bin/true"], cwd=Path("/"), environment=scorecard.bench_env.cold_link_environment(), trace=Path(data))
    result = [rc, diagnostic, [str(path) for path in files]]
"#,
        json!(temp.path().join("true.strace")),
    );
    assert_eq!(result[0], 0, "{result}");
    let files = strings(&result[2]);
    assert!(!files.is_empty());
    assert!(files.iter().all(|file| Path::new(file).is_file()));
}

#[test]
#[ignore = "requires managed Python and Git"]
fn input_identities_include_library_bytes_and_executable_bits() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let library = root.join("libexample.so");
    let response = root.join("link.rsp");
    fs::write(&library, b"first").unwrap();
    fs::write(&response, format!("-L{} -lexample\n", root.display())).unwrap();
    let digest = || {
        scorecard(
            r#"
    import hashlib
    key = load_script("pgo-training-key.py")
    digest = hashlib.sha256()
    key.update_response(digest, Path(data[0]), Path(data[1]), set())
    result = digest.hexdigest()
"#,
            json!([response, root]),
        )
    };
    let before = digest();
    fs::write(&library, b"second").unwrap();
    assert_ne!(digest(), before);
    let identity = scorecard("    result = bench_manifest.file_identities([Path(data)])", json!(library));
    fs::write(&library, b"third!").unwrap();
    let changes = scorecard("    result = bench_manifest.changed_file_identities(data)", identity);
    assert_eq!(changes, json!([library.canonicalize().unwrap()]));

    let repository = root.join("repository");
    fs::create_dir(&repository).unwrap();
    successful(Command::new("git").args(["init", "-q"]).current_dir(&repository));
    let tracked = repository.join("recipe.sh");
    fs::write(&tracked, "#!/bin/sh\nexit 0\n").unwrap();
    successful(Command::new("git").args(["add", "recipe.sh"]).current_dir(&repository));
    let generated = repository.join("generated");
    let fingerprint = |exclude: bool| {
        scorecard(
            "    result = bench_manifest.source_tree_fingerprint(Path(data[0]), excluded_roots=tuple(map(Path, data[1])))",
            json!([repository, if exclude { vec![&generated] } else { vec![] }]),
        )
    };
    let before = fingerprint(false);
    executable(&tracked, "#!/bin/sh\nexit 0\n");
    assert_ne!(fingerprint(false), before);
    fs::create_dir(&generated).unwrap();
    let artifact = generated.join("artifact");
    fs::write(&artifact, "one").unwrap();
    let before = fingerprint(true);
    fs::write(&artifact, "two").unwrap();
    assert_eq!(fingerprint(true), before);
}

#[test]
#[ignore = "requires managed Python"]
fn capture_machine_comes_from_the_first_available_object() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let object = root.join("input.o");
    let script = root.join("run-with");
    let mut header = [0u8; 64];
    header[..6].copy_from_slice(b"\x7fELF\x02\x01");
    header[18..20].copy_from_slice(&183u16.to_le_bytes());
    fs::write(&object, header).unwrap();
    fs::write(&script, "#!/usr/bin/env bash\nD=$(dirname $BASH_SOURCE)\nexec \"${L[@]}\" \\\n  -shared \\\n  $D/input.o \\\n  \"$@\"\n").unwrap();
    let machine = || {
        scorecard(
            "    result = [scorecard.capture_machine(Path(data)), scorecard.HOST_MACHINES['aarch64']]",
            json!(script),
        )
    };
    let first = machine();
    assert_eq!(first[0], first[1]);
    fs::remove_file(object).unwrap();
    assert_eq!(machine()[0], Value::Null);
}
