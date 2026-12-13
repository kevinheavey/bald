use super::super::{python, run, workspace};

#[test]
#[ignore = "requires the validation Python toolchain"]
fn cold_input_cli_requires_distinct_arm_names() {
    let output = run(python().arg(workspace().join("scripts/bench-cold-inputs.py")).args([
        "--inputs",
        ".",
        "--linker",
        "a=/usr/bin/true",
        "--linker",
        "a=/bin/false",
    ]));
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("repeated"), "{output:?}");
}

#[cfg(target_os = "linux")]
mod linux {
    use std::fs;
    use std::path::Path;

    use serde_json::{Value, json};

    use crate::{evaluate, executable, python, workspace};

    fn is_tmpfs(path: &Path) -> bool {
        evaluate(
            r#"from pathlib import Path
result = load_script("bench-cold-inputs.py").filesystem(Path(data))"#,
            json!(path),
        ) == "tmpfs"
    }

    #[test]
    #[ignore = "requires the validation Python toolchain and Linux page-cache eviction"]
    fn eviction_empties_the_page_cache() {
        let directory = tempfile::tempdir_in(workspace().join("scripts")).unwrap();
        let root = directory.path();
        if is_tmpfs(root) {
            eprintln!("skipping: tmpfs pages cannot be evicted");
            return;
        }
        let nested = root.join("inputs/obj");
        fs::create_dir_all(&nested).unwrap();
        let data = nested.join("a.o");
        let size = 4 << 20;
        let mut state = 1_u64;
        let bytes: Vec<_> = (0..size)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect();
        fs::write(&data, &bytes).unwrap();
        fs::File::open(&data).unwrap().sync_all().unwrap();
        assert_eq!(fs::read(&data).unwrap().len(), size);
        let result = evaluate(
            r#"from pathlib import Path
cold = load_script("bench-cold-inputs.py")
files = cold.input_files(Path(data))
before = cold.resident(files)
cold.evict(files)
result = [list(map(str, files)), before, cold.resident(files), cold.MAX_RESIDENT_FRACTION]"#,
            json!(root),
        );
        assert_eq!(result[0], json!([data]));
        assert_eq!(result[1][1], size);
        assert!(result[1][0].as_u64().unwrap() > 0);
        let cached = result[2][0].as_f64().unwrap();
        assert!(cached / size as f64 <= result[3].as_f64().unwrap(), "{result}");
    }

    #[test]
    #[ignore = "requires the validation Python toolchain and Linux page-cache eviction"]
    fn closed_stdio_descendants_finish_before_the_next_eviction() {
        let directory = tempfile::tempdir_in(workspace().join("scripts")).unwrap();
        let root = directory.path();
        if is_tmpfs(root) {
            eprintln!("skipping: tmpfs pages cannot be evicted");
            return;
        }
        let inputs = root.join("inputs/fixture");
        fs::create_dir_all(&inputs).unwrap();
        for (name, bytes) in [("rsp", Vec::new()), ("payload", vec![b'x'; 1 << 20])] {
            let path = inputs.join(name);
            fs::write(&path, bytes).unwrap();
            fs::File::open(path).unwrap().sync_all().unwrap();
        }
        let interpreter = python();
        let linker = root.join("linker");
        let script = r#"
import mmap, os, pathlib, sys, time
marker = pathlib.Path(__file__).with_name("active-child")
if marker.exists():
    stat = pathlib.Path(f"/proc/{marker.read_text()}/stat")
    try:
        state = stat.read_text().rsplit(")", 1)[1].split()[0]
    except FileNotFoundError:
        pass
    else:
        if state not in ("Z", "X"):
            raise RuntimeError("previous linker child still alive")
with open("payload", "rb") as file:
    mapping = mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ)
    if mapping[:] != b"x" * (1 << 20):
        raise RuntimeError("wrong linker input")
    child = os.fork()
    if child == 0:
        for fd in (0, 1, 2):
            os.close(fd)
        time.sleep(0.15)
        os._exit(0)
    marker.write_text(str(child))
    pathlib.Path(sys.argv[sys.argv.index("-o") + 1]).write_bytes(b"linked")
"#;
        executable(&linker, &format!("#!{}\n{script}", interpreter.get_program().to_str().unwrap()));
        let report = root.join("report.json");
        let result = evaluate(
            r#"from argparse import Namespace
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch
cold = load_script("bench-cold-inputs.py")
root, linker, report = data
root = Path(root)
args = Namespace(inputs=root/"inputs", arms={"first": linker, "second": linker},
                 workload=["fixture"], workers=[], widths={}, warm_inputs=False, paired_inputs=False, rounds=2, output_root=root/"out", json=Path(report), fail_above=None)
with patch.object(cold, "parse_args", return_value=args), patch.object(cold, "filesystem", return_value="ext4"), redirect_stdout(sys.stderr):
    status = cold.main()
result = [status, cold.MAX_RESIDENT_FRACTION]"#,
            json!([root, linker, report]),
        );
        assert_eq!(result[0], 0);
        let data: Value = serde_json::from_slice(&fs::read(report).unwrap()).unwrap();
        assert_eq!(data["schema"], "bald.cold-inputs.v2");
        let case = &data["workloads"]["fixture"];
        assert!(case["max_resident_fraction"].as_f64().unwrap() <= result[1].as_f64().unwrap());
        let seconds = case["seconds"].as_object().unwrap();
        assert_eq!(seconds.len(), 2);
        for arm in ["first", "second"] {
            assert_eq!(seconds[arm].as_array().unwrap().len(), 2);
        }
    }

    #[test]
    #[ignore = "requires the validation Python toolchain"]
    fn worker_sweep_checks_widths_residency_and_output_equality() {
        let root = tempfile::tempdir().unwrap();
        let result = evaluate(
            r#"from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch
cold = load_script("bench-cold-inputs.py")
root = Path(data)
directory = root / "inputs" / "fixture"
directory.mkdir(parents=True)
rsp = directory / "rsp"
rsp.write_text("--icf=all main.o")
report = root / "report.json"
args = ["bench", "--inputs", str(root/"inputs"), "--workload", "fixture",
        "--output-root", str(root/"out"), "--rounds", "3", "--linker", "one=/bin/false",
        "--workers", "2", "--workers", "8", "--json", str(report)]
def sweep(warm, resident, change=False):
    widths = []
    def link(command, **kwargs):
        assert Path(command[0]).name == "ld.lld"
        assert command[1] == "@rsp" and command[-2] == "-o"
        widths.append(command[2:-2])
        Path(command[-1]).write_bytes(b"wrong" if change and widths[-1] else b"linked")
        return 1.0, 0, True, ""
    with patch.object(sys, "argv", args + (["--warm-inputs"] if warm else [])), \
         patch.object(cold, "resident", return_value=(resident, 100)), \
         patch.object(cold, "evict") as evict, patch.object(cold.bench_exec, "run", link), \
         redirect_stdout(sys.stderr):
        try:
            assert cold.main() == 0
        except (ValueError, RuntimeError) as error:
            return str(error)
        assert evict.call_count == (0 if warm else len(widths))
    assert widths[:3] == [[], ["--threads=2"], ["--threads=8"]]
    assert all(widths.count(width) == 4 for width in widths[:3])
    return json.loads(report.read_text())["warm_inputs"]
result = [sweep(True, 100), sweep(False, 0), sweep(True, 94), sweep(False, 6), sweep(False, 0, True)]
for flag in ("--threads=4", "-threads 4", "-no-threads", "@nested"):
    rsp.write_text(flag + " main.o")
    result.append(sweep(False, 0))"#,
            json!(root.path()),
        );
        assert_eq!(result[0], true);
        assert_eq!(result[1], false);
        for i in [2, 3] {
            assert!(result[i].as_str().unwrap().contains("residency"), "{result}");
        }
        assert!(result[4].as_str().unwrap().contains("output differs"), "{result}");
        for i in 5..9 {
            assert!(result[i].as_str().unwrap().contains("worker overrides"), "{result}");
        }
    }

    #[test]
    #[ignore = "requires the validation Python toolchain"]
    fn paired_worker_sweep_checks_both_residencies_and_stable_inputs() {
        let root = tempfile::tempdir().unwrap();
        let result = evaluate(
            r#"from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch
cold = load_script("bench-cold-inputs.py")
root = Path(data)
directory = root / "inputs" / "fixture"
directory.mkdir(parents=True)
(directory / "rsp").write_text("main.o")
obj = directory / "main.o"
report = root / "report.json"
args = ["bench", "--inputs", str(root/"inputs"), "--workload", "fixture",
        "--output-root", str(root/"out"), "--rounds", "2", "--linker", "one=/bin/false",
        "--workers", "2", "--paired-inputs", "--json", str(report)]
def pair(change):
    def host(quota):
        return {"cgroup_chain_leaf_to_root": [{"path": "/", "cpu_max": quota}]}
    hosts = [host("max 100000"), host("200000 100000" if change == "quota" else "max 100000")]
    cpus = [{0, 1}, {0} if change == "affinity" else {0, 1}]
    obj.write_bytes(b"object")
    report.unlink(missing_ok=True)
    calls = 0
    def link(command, **kwargs):
        nonlocal calls
        calls += 1
        if calls == 7 and change == "input":
            obj.write_bytes(b"new object")
        wrong = change == "output" and calls > 6
        Path(command[-1]).write_bytes(b"different" if wrong else b"same")
        return 1.0, 0, True, ""
    with patch.object(sys, "argv", args), patch.object(cold, "evict") as evict, \
         patch.object(cold, "linux_host_controls", side_effect=hosts), \
         patch.object(cold.os, "sched_getaffinity", side_effect=cpus), \
         patch.object(cold, "resident", side_effect=[(96, 100)] + [(0, 100)] * 6 + [(100, 100)] * 6), \
         patch.object(cold.bench_exec, "run", link), redirect_stdout(sys.stderr):
        try:
            assert cold.main() == 0
        except RuntimeError as error:
            assert not report.exists()
            return str(error)
        assert calls == 12 and evict.call_count == 7
    result = json.loads(report.read_text())
    assert not result["evicted"]["warm_inputs"] and result["warm"]["warm_inputs"]
    assert result["evicted"]["workloads"]["fixture"]["eviction_retries"] == 1
    assert result["warm"]["workloads"]["fixture"]["eviction_retries"] == 0
    assert result["inputs"]["fixture"]["files"] == 2
    assert len(result["linker_sha256"]) == 64
    return result["schema"]
for change in ("affinity", "quota"):
    assert "affinity or CPU quota changed" in pair(change)
result = [pair(None), pair("output"), pair("input")]"#,
            json!(root.path()),
        );
        assert_eq!(result[0], "bald.worker-pair.v1");
        assert!(result[1].as_str().unwrap().contains("warm output differs"), "{result}");
        assert!(result[2].as_str().unwrap().contains("input files changed"), "{result}");
    }
}
