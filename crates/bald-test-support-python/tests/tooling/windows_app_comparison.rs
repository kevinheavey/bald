use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::evaluate;

fn apps(code: &str, input: Value) -> Value {
    evaluate(
        &format!(
            r#"
import subprocess
from contextlib import redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch
import windows_app_common as common
bench = load_script("bench-windows-apps.py")
probe = load_script("probe-windows-app.py")
capture = load_script("capture-windows-link.py")
with redirect_stdout(sys.stderr):
    try:
{code}
    except (ValueError, OSError) as error:
        result = [type(error).__name__, str(error)]
"#
        ),
        input,
    )
}

fn error(result: &Value, kind: &str, message: &str) {
    assert_eq!(result[0], kind, "{result}");
    assert!(result[1].as_str().unwrap().contains(message), "{result}");
}

fn strings(value: &Value) -> Vec<&str> {
    value.as_array().unwrap().iter().map(|entry| entry.as_str().unwrap()).collect()
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
#[ignore = "requires managed Python"]
fn timed_out_links_save_timing_and_log_and_use_only_the_requested_page_policy() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let result = apps(
        r#"
        root = Path(data["root"])
        manifest = data["manifest"]
        def timeout(command, env, **kwargs):
            seen.append(env.get("BALD_LARGE_PAGES"))
            raise subprocess.TimeoutExpired("bald", 600)
        seen = []
        runs = []
        for arm in data["arms"]:
            with patch.object(bench.subprocess, "run", side_effect=timeout), patch.dict(bench.os.environ) as env:
                env.pop("BALD_LARGE_PAGES", None)
                runs.append(bench.run_sample(manifest, arm, root / "bald.exe", root / arm, 0, probe, root / "lldb.exe", root))
        result = [runs, seen, bench.ARM_ENVIRONMENT]
"#,
        json!({"root": root, "manifest": {"name": "sqlite", "arguments": ["/machine:x64"], "cwd": root},
               "arms": ["bald", "bald-no-large-pages"]}),
    );
    assert_eq!(result[1], json!([null, "0"]));
    for (i, arm) in ["bald", "bald-no-large-pages"].into_iter().enumerate() {
        let sample = &result[0][i];
        assert!(sample.get("failure").is_some(), "{sample}");
        assert!(sample["seconds"].as_f64().unwrap() >= 0.0);
        assert!(root.join(arm).join("link.log").is_file());
        assert_eq!(&read_json(&root.join(arm).join("sample.json")), sample);
        let environment = result[2].get(arm).cloned().unwrap_or(json!({}));
        assert_eq!(sample["environment"], environment);
    }
}

#[test]
#[ignore = "requires managed Python"]
fn sharing_violations_are_retried_and_counted() {
    let result = apps(
        r#"
        held = OSError("in use")
        held.winerror = 32
        missing = OSError("missing")
        missing.winerror = 2
        sample = {}
        with patch.object(bench.time, "sleep"):
            result = [bench.shared_retry(sample, Mock(side_effect=[held, held, "validated"])), sample]
        try:
            bench.shared_retry({}, Mock(side_effect=missing))
        except OSError as error:
            result.append(error.winerror)
"#,
        Value::Null,
    );
    assert_eq!(result[0], "validated");
    assert_eq!(result[1]["sharing_retries"], 2);
    assert_eq!(result[2], 2);
}

#[test]
#[ignore = "requires managed Python"]
fn shared_link_path_revalidates_and_keeps_only_distinct_outputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let result = apps(
        r#"
        root = Path(data["root"])
        link = root / "link-bald"
        contents = iter(data["contents"])
        old_files = []
        def run(command, **kwargs):
            old_files.append((link / "app.exe").exists())
            (link / "app.exe").write_bytes(next(contents).encode())
            (link / "app.exe.pdb").write_bytes(b"pdb")
            return SimpleNamespace(returncode=0)
        validated = {}
        fake = SimpleNamespace(validate=Mock(return_value={"passed": True}))
        with patch.object(bench.subprocess, "run", side_effect=run):
            samples = [bench.run_sample(data["manifest"], "bald", root / "bald.exe", root / str(i),
                                        i, fake, root / "lldb.exe", root, link_directory=link,
                                        validated=validated) for i in range(3)]
        result = [samples, fake.validate.call_count, old_files]
"#,
        json!({"root": root, "contents": ["image", "image", "other"],
               "manifest": {"name": "sqlite", "arguments": ["/machine:x64"], "cwd": root}}),
    );
    assert_eq!(result[1], 2);
    assert_eq!(result[2], json!([false, false, false]));
    assert_eq!(result[0][1]["validation"], json!({"passed": true, "reused_from": root.join("0")}));
    assert_eq!(fs::read(root.join("0/app.exe")).unwrap(), b"image");
    assert!(!root.join("1/app.exe").exists());
    assert_eq!(fs::read(root.join("2/app.exe")).unwrap(), b"other");
    // Joined per component: "2/app.exe" keeps its '/' on Windows, where
    // Python's path has '\'.
    assert_eq!(result[0][2]["artifacts"][0]["path"], json!(root.join("2").join("app.exe")));
}

#[test]
#[ignore = "requires managed Python"]
fn prehashed_outputs_are_rechecked_after_native_validation() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let image = root.join("app.exe");
    fs::write(&image, b"image").unwrap();
    fs::write(root.join("app.exe.pdb"), b"pdb").unwrap();
    let result = apps(
        r#"
        root = Path(data["root"])
        image = Path(data["image"])
        before = common.output_artifacts(image)
        config = {"file": root / "source.c", "line": 1, "arguments": [],
                  "variables": [], "patterns": [], "stack": []}
        process = SimpleNamespace(returncode=0, stdout="", stderr="")
        with patch.object(probe, "functional_cases", return_value=[{"arguments": [], "exit_code": 0}]), \
             patch.object(probe, "debug_config", return_value=config), patch.object(probe, "check_debug"), \
             patch.object(probe.subprocess, "run", return_value=process), \
             patch.object(common, "output_artifacts", wraps=common.output_artifacts) as hashes:
            def validate():
                try:
                    return probe.validate(data["manifest"], image, root, root / "lldb", root, artifacts=before)
                except ValueError as error:
                    return [type(error).__name__, str(error)]
            result = [validate(), hashes.call_count]
            (root / "app.exe.pdb").write_bytes(b"changed")
            result.append(validate())
"#,
        json!({"root": root, "image": image, "manifest": {"name": "sqlite", "fixture_directory": root, "source": {"directory": root}}}),
    );
    assert_eq!(result[0]["passed"], true);
    assert_eq!(result[1], 1);
    error(&result[2], "ValueError", "changed during validation");
}

#[test]
#[ignore = "requires managed Python"]
fn blender_runtime_uses_real_directories_and_verifies_cache() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let source = root.join("source");
    let mut inputs = Vec::new();
    for name in ["blender.crt", "blender.shared"] {
        let dir = source.join(name);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join(format!("{name}.manifest"));
        fs::write(&path, name).unwrap();
        inputs.push(path);
    }
    let result = apps(
        r#"
        root = Path(data["root"])
        manifest = {"runtime_directory": data["source"], "inputs": [common.record(Path(path)) for path in data["inputs"]]}
        first, second = root / "samples/first", root / "samples/second"
        made = bench.blender_runtime(manifest, first)
        bench.blender_runtime(manifest, second)
        paths = [Path(item["path"]) for item in made]
        result = [[str(path), path.samefile(second / path.relative_to(first))] for path in paths]
        paths[0].write_bytes(b"corrupted runtime")
        try:
            bench.blender_runtime(manifest, root / "samples/third")
        except ValueError as error:
            result.append([type(error).__name__, str(error)])
"#,
        json!({"root": root, "source": source, "inputs": inputs}),
    );
    assert_eq!(result.as_array().unwrap().len(), 3);
    for entry in &result.as_array().unwrap()[..2] {
        let path = Path::new(entry[0].as_str().unwrap());
        assert!(!path.parent().unwrap().is_symlink());
        assert_eq!(entry[1], true);
    }
    error(&result[2], "ValueError", "cache differs");
}

fn capture(root: &Path, inputs: &[&str]) -> Value {
    apps(
        r#"
        root = Path(data["root"])
        with patch.dict("os.environ", {"LIB": "", "BALD_CAPTURE_PREPARATION": "{}"}):
            capture.capture(data["inputs"], root, root / "capture", "fixture")
        result = json.loads((root / "capture/capture.json").read_text())
"#,
        json!({"root": root, "inputs": inputs}),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn capture_keeps_library_basename_for_defaultlib_matching() {
    let temp = tempfile::tempdir().unwrap();
    fs::write(temp.path().join("python311.lib"), b"library").unwrap();
    let manifest = capture(temp.path(), &["python311.lib"]);
    let path = Path::new(manifest["arguments"][0].as_str().unwrap());
    assert_eq!(path.file_name().unwrap(), "python311.lib");
    assert_eq!(fs::read(path).unwrap(), b"library");
}

fn type_server_object(path: &Path, bigobj: bool) -> Vec<u8> {
    let mut record = vec![0x15, 0x15];
    record.extend([0; 16]);
    record.extend(1u32.to_le_bytes());
    record.extend(path.to_str().unwrap().as_bytes());
    record.push(0);
    let mut types = vec![4, 0, 0, 0];
    types.extend(u16::try_from(record.len()).unwrap().to_le_bytes());
    types.extend(record);
    let mut header = if bigobj {
        let mut header = vec![0; 56];
        header[2..4].copy_from_slice(&[0xff, 0xff]);
        header[4..6].copy_from_slice(&2u16.to_le_bytes());
        header[44..48].copy_from_slice(&1u32.to_le_bytes());
        header
    } else {
        let mut header = vec![0; 20];
        header[..2].copy_from_slice(&[0x64, 0x86]);
        header[2..4].copy_from_slice(&1u16.to_le_bytes());
        header
    };
    let mut section = [0; 40];
    section[..8].copy_from_slice(b".debug$T");
    section[16..20].copy_from_slice(&(types.len() as u32).to_le_bytes());
    let offset = (header.len() + section.len()) as u32;
    section[20..24].copy_from_slice(&offset.to_le_bytes());
    header.extend(section);
    header.extend(types);
    header
}

#[test]
#[ignore = "requires managed Python"]
fn capture_keeps_pdb_type_servers_beside_the_archives_naming_them() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let server = root.join("build/Game.pdb");
    let other = root.join("other/Tools.pdb");
    for (path, contents) in [(&server, b"compiler pdb".as_slice()), (&other, b"other compiler pdb")] {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }
    let mut archive = b"!<arch>\n".to_vec();
    for (name, bytes) in [("/", vec![]), ("unity_0.obj/", type_server_object(&server, true))] {
        archive.extend(format!("{name:<16}{0:<12}{0:<6}{0:<6}{0:<8}{:<10}`\n", bytes.len()).as_bytes());
        let padding = bytes.len() % 2 == 1;
        archive.extend(bytes);
        if padding {
            archive.push(b'\n');
        }
    }
    fs::write(root.join("game.lib"), archive).unwrap();
    fs::write(root.join("tools.obj"), type_server_object(&other, false)).unwrap();
    let servers = apps(
        "        result = [sorted(common.type_servers(Path(path))) for path in data]",
        json!([root.join("game.lib"), root.join("tools.obj")]),
    );
    assert_eq!(servers, json!([[server], [other]]));
    let manifest = capture(root, &["game.lib", "tools.obj"]);
    let inputs = manifest["inputs"].as_array().unwrap();
    for (index, name, contents) in
        [(0, "Game.pdb", b"compiler pdb".as_slice()), (1, "Tools.pdb", b"other compiler pdb")]
    {
        let captured = Path::new(manifest["arguments"][index].as_str().unwrap()).with_file_name(name);
        assert_eq!(fs::read(&captured).unwrap(), contents);
        assert!(inputs.iter().any(|item| item["path"] == json!(captured)));
    }
}

#[test]
#[ignore = "requires managed Python"]
fn optional_output_artifacts_are_hashed() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let image = root.join("app.exe");
    fs::write(&image, b"image").unwrap();
    fs::write(root.join("app.exe.pdb"), b"pdb").unwrap();
    let hashes = || apps("        result = common.output_artifacts(Path(data))", json!(image));
    assert_eq!(hashes().as_array().unwrap().len(), 2);
    for suffix in [".lib", ".manifest"] {
        fs::write(root.join(format!("app.exe{suffix}")), suffix).unwrap();
    }
    let before = hashes();
    assert_eq!(before.as_array().unwrap().len(), 4);
    fs::write(root.join("app.exe.manifest"), b"changed").unwrap();
    assert_ne!(before, hashes());
}

#[test]
#[ignore = "requires managed Python"]
fn execution_order_balances_positions_and_predecessors() {
    for (slot, valid, invalid) in [
        ("ARMS", &[6, 12, 18][..], [-6, 4, 8]),
        ("ARMS_WITH_LLD", &[8, 16, 24][..], [-8, 4, 12]),
        ("ARMS_WITH_BALD_SMALL_PAGES", &[8, 16][..], [-8, 4, 12]),
    ] {
        let orders = |rounds| {
            apps(
                r#"
        arms = getattr(bench, data[0])
        result = [arms, bench.comparison_orders(data[1], arms)]
"#,
                json!([slot, rounds]),
            )
        };
        for &rounds in valid {
            let result = orders(rounds);
            let arms: BTreeSet<_> = strings(&result[0]).into_iter().collect();
            let orders = result[1].as_array().unwrap();
            let mut previous = *strings(&orders[0]).last().unwrap();
            let mut transitions = BTreeMap::new();
            let mut positions = BTreeMap::new();
            for row in &orders[1..] {
                let row = strings(row);
                assert_eq!(row.iter().copied().collect::<BTreeSet<_>>(), arms);
                for (position, arm) in row.into_iter().enumerate() {
                    *transitions.entry((previous, arm)).or_insert(0) += 1;
                    *positions.entry((position, arm)).or_insert(0) += 1;
                    previous = arm;
                }
            }
            let count = rounds as usize / arms.len();
            assert_eq!(transitions.len(), arms.len().pow(2));
            assert_eq!(positions.len(), arms.len().pow(2));
            assert!(transitions.values().chain(positions.values()).all(|n| *n == count));
        }
        assert_eq!(orders(0)[1].as_array().unwrap().len(), 1);
        for rounds in invalid {
            error(&orders(rounds), "ValueError", "");
        }
    }
}

#[test]
#[ignore = "requires managed Python"]
fn content_changes_invalidate_corpus() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("input.obj");
    fs::write(&path, b"abcd").unwrap();
    let manifest = apps(
        r#"
        records = [common.record(Path(data))]
        result = {"schema": common.SCHEMA, "prepared": True, "inputs": records,
                  "input_content_sha256": common.content_identity(records)}
"#,
        json!(path),
    );
    let verify = || apps("        common.verify_inputs(data)\n        result = None", manifest.clone());
    assert_eq!(verify(), Value::Null);
    fs::write(path, b"efgh").unwrap();
    error(&verify(), "ValueError", "input changed");
}

#[test]
#[ignore = "requires managed Python"]
fn replay_preserves_link_semantics_and_rejects_unhandled_side_outputs() {
    let replay = |args, arm: &str| {
        apps("        result = common.replay_arguments(data[0], Path('new.exe'), data[1])", json!([args, arm]))
    };
    let old = ["a.obj", "/OUT:old.exe", "/PDB:old.pdb", "/DEBUG:FULL", "/OPT:REF,ICF", "/INCREMENTAL:NO"];
    assert_eq!(
        replay(old.to_vec(), "bald"),
        json!(["a.obj", "/DEBUG:FULL", "/OPT:REF,ICF", "/INCREMENTAL:NO", "/OUT:new.exe", "/PDB:new.exe.pdb"])
    );
    let with_lib: Vec<_> = old.into_iter().chain(["/IMPLIB:old.lib"]).collect();
    assert!(strings(&replay(with_lib, "lld")).contains(&"/IMPLIB:new.exe.lib"));
    for flag in ["/MAP:original.map", "/PDBSTRIPPED:original.pdb", "/LINKREPRO:original", "/INCREMENTAL"] {
        error(&replay(vec![flag], "bald"), "ValueError", "");
    }
    for (arm, flag) in [("rad", "/rad_large_pages:no"), ("rad-large-pages", "/rad_large_pages")] {
        let result = replay(vec!["a.obj"], arm);
        assert!(strings(&result).contains(&flag));
        assert!(strings(&result).contains(&"/rad_env_lib:no"));
    }
}

#[test]
#[ignore = "requires managed Python"]
fn reads_utf16_response_and_rejects_cycles() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("args.rsp");
    let mut bytes = vec![0xff, 0xfe];
    bytes.extend("@args.rsp".encode_utf16().flat_map(u16::to_le_bytes));
    fs::write(&path, bytes).unwrap();
    assert_eq!(apps("        result = common.read_text(Path(data))", json!(path)), "@args.rsp");
    let result = apps(
        r#"
        with patch.object(common, "arguments", side_effect=str.split):
            result = common.expand(["@args.rsp"], Path(data))
"#,
        json!(temp.path()),
    );
    error(&result, "ValueError", "cycle");
}

#[test]
#[ignore = "requires managed Python"]
fn output_retention_cannot_overwrite() {
    let temp = tempfile::tempdir().unwrap();
    let result = apps(
        "        result = bench.run_sample({}, 'bald', Path('bald.exe'), Path(data), 0, None, None, None)",
        json!(temp.path()),
    );
    error(&result, "FileExistsError", "");
}

#[test]
#[ignore = "requires managed Python"]
fn compiler_and_linker_probes_check_success_and_rejection() {
    let result = apps(
        r#"
        result = [probe.functional_cases("clang", Path("fixture with spaces"))]
        try:
            probe.functional_cases("lld", Path("fixtures"))
        except ValueError as error:
            result.append([type(error).__name__, str(error)])
        for directory in data:
            result.append(probe.functional_cases("lld", Path("fixtures"), Path(directory)))
"#,
        json!(["sample one", "sample two"]),
    );
    assert_eq!(result[0][0]["exit_code"], 0);
    assert_eq!(result[0][1]["exit_code"], 1);
    assert!(result[0][0]["stdout_contains"].as_str().unwrap().contains("ret i32 42"));
    assert!(result[0][1]["stderr_contains"].as_str().unwrap().contains("BALD_EXPECTED_DIAGNOSTIC"));
    assert_eq!(
        strings(&result[0][0]["arguments"]).last().unwrap(),
        &Path::new("fixture with spaces").join("compile.cpp").to_str().unwrap()
    );
    error(&result[1], "ValueError", "");
    assert_ne!(result[2][0]["run_output"], result[3][0]["run_output"]);
    assert_eq!(result[2][0]["output_exit_code"], 42);
    assert_eq!(result[2][1]["exit_code"], 1);
}

#[test]
#[ignore = "requires managed Python"]
fn blender_python_failure_is_fatal() {
    let result = apps("        result = probe.functional_cases('blender', Path('fixtures'))[0]", Value::Null);
    let args = strings(&result["arguments"]);
    assert!(args.windows(2).any(|pair| pair == ["--python-exit-code", "1"]));
    assert_eq!(result["stderr_forbidden"], "Traceback");
}

fn samples() -> Vec<Value> {
    let arms = apps("        result = bench.ARMS_WITH_LLD", Value::Null);
    strings(&arms)
        .into_iter()
        .flat_map(|arm| {
            (0..8).map(move |round| {
                json!({"arm": arm, "round": round, "seconds": (round + 1) * if arm == "bald" { 1 } else { 2 },
                "validation": {"passed": true}})
            })
        })
        .collect()
}

fn summarize(samples: &[Value], rounds: u32) -> Value {
    apps("        result = bench.summarize(data[0], data[1], bench.ARMS_WITH_LLD)", json!([samples, rounds]))
}

#[test]
#[ignore = "requires managed Python"]
fn pairs_by_round_and_reports_slow_samples() {
    let mut rows = samples();
    rows.reverse();
    let result = summarize(&rows, 8);
    assert_eq!(result["rad"]["paired_competitor_over_bald"], 2.0);
    assert_eq!(result["rad"]["paired_ratio_bootstrap_95_percent"], json!([2.0, 2.0]));
    rows.reverse();
    for row in &mut rows {
        row["seconds"] = json!(1.0);
    }
    rows[0]["seconds"] = json!(9.0);
    rows.push(json!({"arm": "bald", "round": -1, "seconds": 100.0, "validation": {"passed": true}}));
    let result = &summarize(&rows, 8)["bald"];
    assert_eq!(result["median_seconds"], 1.0);
    assert_eq!(result["mean_seconds"], 2.0);
    assert_eq!(result["min_seconds"], 1.0);
    assert_eq!(result["max_seconds"], 9.0);
    assert!((result["sample_stdev_seconds"].as_f64().unwrap() - 8.0f64.sqrt()).abs() < 1e-7);
}

#[test]
#[ignore = "requires managed Python"]
fn only_complete_validated_rounds_are_competitive() {
    let original = samples();
    for mutation in ["missing", "failed", "duplicate", "diagnostic"] {
        let mut rows = original.clone();
        let rad = rows.iter().position(|row| row["arm"] == "rad").unwrap();
        match mutation {
            "missing" => {
                rows.remove(rad);
            }
            "failed" => rows[rad]["validation"]["passed"] = json!(false),
            "duplicate" => rows[rad]["round"] = json!(1),
            _ => (),
        }
        let result = summarize(&rows, if mutation == "diagnostic" { 0 } else { 8 });
        assert_eq!(result["rad"]["eligible"], false);
        assert!(result["rad"].get("paired_competitor_over_bald").is_none());
    }
    let mut rows = original;
    rows[0]["validation"]["passed"] = json!(false);
    let result = summarize(&rows, 8);
    assert_eq!(result["rad"]["eligible"], true);
    assert!(result["rad"].get("paired_competitor_over_bald").is_none());
}

#[test]
#[ignore = "requires managed Python"]
fn debug_validation_requires_actual_frame_source_types_values_and_stack() {
    let valid = "stop reason = breakpoint 1.1\nframe #0: Main::setup at main.cpp:11\n(int) argc = 3\n";
    let config = json!({"file": "main.cpp", "line": 10, "patterns": [r"\(int\) argc = 3\b"], "stack": ["Main::setup"]});
    let check = |text: &str, status| {
        apps(
            r#"
        details = data["config"]
        details["file"] = Path(details["file"])
        probe.check_debug(data["text"], details, data["status"])
        result = None
"#,
            json!({"config": config, "text": text, "status": status}),
        )
    };
    assert_eq!(check(valid, 0), Value::Null);
    for (from, to) in [
        ("frame #0:", "Breakpoint 1:"),
        ("argc = 3", "argc = 4"),
        ("(int)", "(bool)"),
        ("Main::setup", "unknown"),
        ("main.cpp:11", "main.cpp:99"),
    ] {
        error(&check(&valid.replace(from, to), 0), "ValueError", "");
    }
    error(&check(valid, 1), "ValueError", "");
}
