use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use super::evaluate;

const SUFFIXES: [&str; 3] = ["dll", "pdb", "lib"];

fn chrome(body: &str, root: &Path, args: Value) -> Value {
    evaluate(
        &format!(
            r#"
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import Mock, patch
benchmark = load_script("bench-chromium-windows.py")
root = Path(data["root"])
path = root / "comparison.json"
args = data["args"]
with redirect_stdout(sys.stderr):
    try:
{body}
    except RuntimeError as error:
        result = [type(error).__name__, str(error)]
"#
        ),
        json!({"root": root, "args": args}),
    )
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn sha256(path: &Path) -> Value {
    chrome("        result = benchmark.sha256(Path(args))", path.parent().unwrap(), json!(path))
}

fn error(result: &Value, expected: &str) {
    assert_eq!(result[0], "RuntimeError", "{result}");
    assert!(result[1].as_str().unwrap().contains(expected), "{result}");
}

fn round_bytes(suffix: &str, round: u32) -> String {
    format!("{suffix} round {round}")
}

struct Comparison {
    temp: tempfile::TempDir,
    report: Value,
}

impl Comparison {
    fn new() -> Self {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let mut rounds = Vec::new();
        for round in 0..3 {
            let directory = root.join(round.to_string());
            fs::create_dir(&directory).unwrap();
            let mut files = Vec::new();
            for suffix in SUFFIXES {
                let path = directory.join(format!("chrome.{suffix}"));
                fs::write(&path, round_bytes(suffix, round)).unwrap();
                files.push(path);
            }
            rounds.push(files);
        }
        let identities = chrome(
            "        result = [[benchmark.sha256(Path(path)) for path in row] for row in args]",
            root,
            json!(rounds),
        );
        let mut samples = Vec::new();
        for round in 0..3 {
            let mut outputs = Vec::new();
            for (index, suffix) in SUFFIXES.into_iter().enumerate() {
                let path = root.join(format!("chrome.{suffix}"));
                let contents = round_bytes(suffix, round);
                fs::write(&path, &contents).unwrap();
                outputs
                    .push(json!({"path": path, "bytes": contents.len(), "sha256": identities[round as usize][index]}));
            }
            let dll = outputs[0]["sha256"].as_str().unwrap().to_uppercase();
            let pdb = outputs[1]["sha256"].as_str().unwrap().to_uppercase();
            samples.push(json!({
                "arm": "bald", "round": round, "warmup": round == 0,
                "exit_code": 0, "outputs": outputs,
                "validation": {"runtime": {"exit_code": 0, "timed_out": false, "dll_sha256": dll},
                               "debug": {"passed": true, "dll_sha256": dll, "pdb_sha256": pdb}},
            }));
        }
        let report = json!({
            "tools": {"bald": {}}, "orders": [["bald"], ["bald"]],
            "finished_utc": "2026-09-06T00:00:00Z", "samples": samples,
        });
        Self { temp, report }
    }

    fn root(&self) -> &Path {
        self.temp.path()
    }

    fn path(&self) -> PathBuf {
        self.root().join("comparison.json")
    }

    fn working(&self, suffix: &str) -> PathBuf {
        self.root().join(format!("chrome.{suffix}"))
    }

    fn save(&self) {
        fs::write(self.path(), self.report.to_string()).unwrap();
    }

    fn saved(&self) -> Value {
        read_json(&self.path())
    }

    fn retain(&mut self, round: usize, free: u64) -> Value {
        self.save();
        let result = chrome(
            r#"
        report = json.loads(path.read_text())
        with patch.object(benchmark.shutil, "disk_usage") as usage:
            usage.return_value.free = args["free"]
            benchmark.retain_sample_outputs(report, report["samples"][args["round"]], root / "all-artifacts")
        result = report
"#,
            self.root(),
            json!({"round": round, "free": free}),
        );
        if result.is_object() {
            self.report = result;
            return Value::Null;
        }
        result
    }

    fn retain_all(&mut self) {
        for round in 0..3 {
            for suffix in SUFFIXES {
                fs::copy(self.root().join(round.to_string()).join(format!("chrome.{suffix}")), self.working(suffix))
                    .unwrap();
            }
            assert_eq!(self.retain(round, 100 << 30), Value::Null);
        }
    }

    fn retained(&self, round: usize, index: usize) -> PathBuf {
        let result = chrome(
            "        result = str(benchmark.retained_path(args[0], 'bald', args[1]))",
            self.root(),
            json!([self.report, self.report["samples"][round]["outputs"][index]]),
        );
        PathBuf::from(result.as_str().unwrap())
    }

    fn validate(&self) -> Value {
        self.save();
        chrome(
            r#"
        with patch.object(benchmark, "run_probes", side_effect=AssertionError("unexpected native probe")):
            benchmark.validate_report(root, root, path)
        result = None
"#,
            self.root(),
            Value::Null,
        )
    }

    fn archive(&self) -> Value {
        chrome("        benchmark.archive_final_outputs(path)\n        result = None", self.root(), Value::Null)
    }

    fn prepare_recovery(&mut self) {
        self.retain_all();
        let input = self.root().join("input.obj");
        let tool = self.root().join("linker");
        fs::write(&input, b"pinned input").unwrap();
        fs::write(&tool, b"pinned linker").unwrap();
        let inventory = chrome("        result = benchmark.inventory([Path(args)])", self.root(), json!(input));
        self.report["tools"] = json!({"bald": {"path": tool, "sha256": sha256(&tool)}});
        self.report["artifact_directory"] = json!(self.root().join("all-artifacts"));
        self.report["response_sha256"] = json!("a".repeat(64));
        self.report["input_inventory_sha256"] = inventory;
        self.report.as_object_mut().unwrap().remove("finished_utc");
        for (round, sample) in self.report["samples"].as_array_mut().unwrap().iter_mut().enumerate() {
            sample["elapsed_seconds"] = json!((round + 1) as f64);
        }
        fs::remove_file(self.retained(2, 1)).unwrap();
        let sha = self.report["samples"][2]["outputs"][1]["sha256"].clone();
        self.report["artifact_archive"]["files"].as_array_mut().unwrap().retain(|item| item["sha256"] != sha);
    }

    fn recover(&self) -> Value {
        self.save();
        chrome(
            r#"
        input = root / "input.obj"
        with patch.object(benchmark, "capture_inputs", return_value=(None, None, None, None, [input])), \
             patch.object(benchmark, "run_probes", side_effect=AssertionError("must not rerun validation")), \
             patch.object(benchmark.shutil, "disk_usage") as usage:
            usage.return_value.free = 100 * 1024**3
            benchmark.finish_report(root, root, path)
        result = None
"#,
            self.root(),
            Value::Null,
        )
    }
}

#[test]
#[ignore = "requires managed Python"]
fn distinct_validated_outputs_are_accepted_from_the_archive() {
    let mut comparison = Comparison::new();
    comparison.retain_all();
    assert_eq!(comparison.validate(), Value::Null);
    assert_eq!(comparison.saved()["complete"], true);
}

#[test]
#[ignore = "requires managed Python"]
fn identical_outputs_reuse_proof_and_distinct_outputs_run_probes() {
    let comparison = Comparison::new();
    let mut samples = comparison.report["samples"].clone();
    samples[1]["outputs"] = samples[0]["outputs"].clone();
    let result = chrome(
        r#"
        cache = {}
        probes = [Mock(return_value=sample.pop("validation")) for sample in args]
        for stem, sample, probe in zip(("one", "two", "three"), args, probes):
            benchmark.validate_sample(sample, stem, cache, probe)
        result = [[probe.call_count for probe in probes], args,
                  benchmark.matches_validation(args[1], args[1]["validation"])]
"#,
        comparison.root(),
        samples,
    );
    assert_eq!(result[0], json!([1, 0, 1]));
    assert_eq!(result[1][1]["validation"]["reused_from"], "one");
    assert_eq!(result[2], true);
    assert!(result[1][2]["validation"].get("reused_from").is_none());
}

#[test]
#[ignore = "requires managed Python"]
fn probe_for_different_outputs_is_rejected() {
    let comparison = Comparison::new();
    let mut sample = comparison.report["samples"][0].clone();
    sample.as_object_mut().unwrap().remove("validation");
    let result = chrome(
        "        benchmark.validate_sample(args[0], 'one', {}, lambda: args[1])\n        result = None",
        comparison.root(),
        json!([sample, comparison.report["samples"][1]["validation"]]),
    );
    error(&result, "Validation used different bald artifacts");
}

#[test]
#[ignore = "requires managed Python"]
fn missing_mismatched_or_failed_native_validation_is_rejected() {
    let mut comparison = Comparison::new();
    comparison.retain_all();
    let original = comparison.report.clone();
    for mutation in ["missing", "pdb", "failed"] {
        comparison.report = original.clone();
        let reference = comparison.report["samples"][2]["outputs"][1]["sha256"].clone();
        let sample = &mut comparison.report["samples"][0];
        match mutation {
            "missing" => {
                sample.as_object_mut().unwrap().remove("validation");
            }
            "pdb" => sample["validation"]["debug"]["pdb_sha256"] = reference,
            "failed" => sample["validation"]["debug"]["passed"] = json!(false),
            _ => unreachable!(),
        }
        error(&comparison.validate(), "Sample outputs lack matching native validation");
        assert_eq!(comparison.saved()["complete"], false);
    }
}

#[test]
#[ignore = "requires managed Python"]
fn replaced_final_artifact_revokes_previous_completion() {
    let mut comparison = Comparison::new();
    comparison.retain_all();
    comparison.report["complete"] = json!(true);
    fs::write(comparison.retained(2, 1), "replacement").unwrap();
    error(&comparison.validate(), "artifact has been replaced");
    assert_eq!(comparison.saved()["complete"], false);
}

#[test]
#[ignore = "requires managed Python"]
fn unfinished_measurement_cannot_be_finalized() {
    let mut comparison = Comparison::new();
    comparison.report.as_object_mut().unwrap().remove("finished_utc");
    error(&comparison.validate(), "rounds have not completed");
}

#[test]
#[ignore = "requires managed Python"]
fn unvalidated_comparison_cannot_archive_outputs() {
    let comparison = Comparison::new();
    comparison.save();
    error(&comparison.archive(), "fully validated comparison");
    assert!(!comparison.root().join("artifacts").exists());
}

#[test]
#[ignore = "requires managed Python"]
fn distinct_samples_survive_working_output_overwrite() {
    let mut comparison = Comparison::new();
    comparison.retain_all();
    assert_eq!(comparison.report["artifact_archive"]["files"].as_array().unwrap().len(), 9);
    for suffix in SUFFIXES {
        fs::write(comparison.working(suffix), "later unrelated run").unwrap();
    }
    assert_eq!(comparison.validate(), Value::Null);
    assert_eq!(comparison.archive(), Value::Null);
    let saved = comparison.saved();
    assert_eq!(saved["complete"], true);
    assert_eq!(saved["artifact_archive"]["complete"], true);
    assert_eq!(saved["artifact_archive"]["files"].as_array().unwrap().len(), 9);
}

#[test]
#[ignore = "requires managed Python"]
fn identical_content_reuses_an_independently_verified_copy() {
    let mut comparison = Comparison::new();
    comparison.retain_all();
    assert_eq!(comparison.retain(2, 100 << 30), Value::Null);
    assert_eq!(comparison.report["artifact_archive"]["files"].as_array().unwrap().len(), 9);
    fs::write(comparison.retained(2, 0), "damaged archive").unwrap();
    error(&comparison.retain(2, 100 << 30), "Retained sample output has been replaced");
}

#[test]
#[ignore = "requires managed Python"]
fn missing_or_corrupt_early_artifacts_invalidate_comparison() {
    let mut comparison = Comparison::new();
    comparison.retain_all();
    let original = comparison.report.clone();
    comparison.report["artifact_archive"]["files"].as_array_mut().unwrap().remove(0);
    error(&comparison.validate(), "archive is missing");
    assert_eq!(comparison.saved()["complete"], false);
    comparison.report = original;
    fs::write(comparison.retained(0, 0), "bad").unwrap();
    error(&comparison.validate(), "Retained sample artifact has been replaced");
    assert_eq!(comparison.saved()["complete"], false);
}

#[test]
#[ignore = "requires managed Python"]
fn low_space_preserves_working_output() {
    let mut comparison = Comparison::new();
    error(&comparison.retain(2, 0), "Insufficient archive space");
    assert_eq!(sha256(&comparison.working("dll")), comparison.report["samples"][2]["outputs"][0]["sha256"]);
}

#[test]
#[ignore = "requires managed Python"]
fn archive_reaudit_failure_revokes_completion() {
    let mut comparison = Comparison::new();
    comparison.retain_all();
    assert_eq!(comparison.validate(), Value::Null);
    assert_eq!(comparison.archive(), Value::Null);
    fs::write(comparison.retained(0, 0), "bad").unwrap();
    error(&comparison.archive(), "Retained sample artifact has been replaced");
    let saved = comparison.saved();
    assert_eq!(saved["complete"], false);
    assert_eq!(saved["artifact_archive"]["complete"], false);
}

#[test]
#[ignore = "requires managed Python"]
fn finalizing_after_validation_reads_archive_once() {
    let mut comparison = Comparison::new();
    comparison.retain_all();
    comparison.save();
    let result = chrome(
        r#"
        with patch.object(benchmark, "verify_sample_archive", wraps=benchmark.verify_sample_archive) as verify:
            benchmark.validate_report(root, root, path)
            benchmark.archive_final_outputs(path, audited=True)
            result = [verify.call_count]
            benchmark.archive_final_outputs(path)
            result.append(verify.call_count)
"#,
        comparison.root(),
        Value::Null,
    );
    assert_eq!(result, json!([1, 2]));
    assert_eq!(comparison.saved()["artifact_archive"]["complete"], true);
}

#[test]
#[ignore = "requires managed Python"]
fn final_archive_failure_recovers_without_changing_timings() {
    let mut comparison = Comparison::new();
    comparison.prepare_recovery();
    assert_eq!(comparison.recover(), Value::Null);
    let saved = comparison.saved();
    assert_eq!(saved["complete"], true);
    assert_eq!(saved["artifact_archive"]["complete"], true);
    let timings: Vec<_> = saved["samples"].as_array().unwrap().iter().map(|s| &s["elapsed_seconds"]).collect();
    assert_eq!(timings, [&json!(1.0), &json!(2.0), &json!(3.0)]);
    assert_eq!(saved["statistics_seconds"]["bald"]["mean"], 2.5);
    assert_eq!(saved["artifact_archive"]["files"].as_array().unwrap().len(), 9);
    let recovery = &saved["completion_recovery"];
    let backup = Path::new(recovery["prior_report_path"].as_str().unwrap());
    assert_eq!(sha256(backup), recovery["prior_report_sha256"]);
    assert!(read_json(backup).get("finished_utc").is_none());
}

#[test]
#[ignore = "requires managed Python"]
fn recovery_rejects_missing_or_reordered_measurements() {
    let mut comparison = Comparison::new();
    comparison.prepare_recovery();
    let samples = comparison.report["samples"].clone();
    comparison.report["samples"] = json!([samples[0], samples[1]]);
    error(&comparison.recover(), "scheduled measurement rounds");
    comparison.report["samples"] = json!([samples[1], samples[0], samples[2]]);
    error(&comparison.recover(), "scheduled measurement rounds");
}

#[test]
#[ignore = "requires managed Python"]
fn recovery_rejects_replaced_unarchived_output() {
    let mut comparison = Comparison::new();
    comparison.prepare_recovery();
    fs::write(comparison.working("pdb"), "another link").unwrap();
    error(&comparison.recover(), "changed before retention");
    assert_eq!(comparison.saved()["complete"], false);
}

#[test]
#[ignore = "requires managed Python"]
fn recovery_rejects_changed_inputs() {
    let mut comparison = Comparison::new();
    comparison.prepare_recovery();
    fs::write(comparison.root().join("input.obj"), "new object contents").unwrap();
    error(&comparison.recover(), "Inputs changed");
}

#[test]
#[ignore = "requires managed Python"]
fn recovery_requires_original_native_validation() {
    let mut comparison = Comparison::new();
    comparison.prepare_recovery();
    comparison.report["samples"][2].as_object_mut().unwrap().remove("validation");
    error(&comparison.recover(), "already have matching native validation");
}
