use std::fs;
use std::os::unix::fs::symlink;
use std::path::PathBuf;

use serde_json::{Value, json};

use super::super::evaluate;

const EXPORT_COUNT: usize = 1003;

struct Case {
    root: tempfile::TempDir,
}

impl Case {
    fn new() -> Self {
        let root = tempfile::tempdir().unwrap();
        fs::create_dir(root.path().join("fixture")).unwrap();
        for arm in ["base", "candidate", "reference"] {
            fs::write(root.path().join(arm), arm).unwrap();
        }
        symlink(root.path().join("reference"), root.path().join("ld.lld")).unwrap();
        let padding = "x".repeat(1024);
        let extra: Vec<_> = (0..1000).map(|i| format!("export_{i}{padding}")).collect();
        let extra = serde_json::to_string(&extra).unwrap();
        // ELF symbol names can contain bytes outside UTF-8.
        let reference = format!(r#"["alpha\nline","nonascii_\u2603","byte_\udcff",{}"#, &extra[1..]);
        fs::write(root.path().join("exports.json"), reference).unwrap();
        Self { root }
    }

    fn run(&self, name: &str, config: Value) -> Value {
        let root = self.root.path();
        fs::write(root.join("fixture/rsp"), config["response"].as_str().unwrap_or("")).unwrap();
        let result = evaluate(
            r#"
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch
article = load_script("bench-article.py")
root = Path(data["root"])
dest = root / data["name"]
options = data["config"]
names = json.loads((root / "exports.json").read_text())
argv = ["bench-article.py", "--control", str(root / "base"), "--candidate", str(root / "candidate"),
        "--name", "test", "--rounds", "3", "--workloads", "fixture", "--modes", options.get("mode", "fresh"),
        "--control-linker", options.get("control", "bald"), "--allow-layout-change",
        "--input-root", str(root), "--output-dir", str(dest)]
base_names, candidate_names = names, names
if options.get("extra_base_export"):
    base_names = names + ["extra_version_node"]
if options.get("changed_export"):
    candidate_names = names[:-1] + [names[-1] + "changed"]
if options.get("missing_required"):
    candidate_names = names[:2]
export_sets = [set(base_names), set(candidate_names)]
if options.get("reference"):
    argv += ["--reference", str(root / "ld.lld")]
    export_sets.insert(0, set(names[:3]))
calls = []
def run(command, **kwargs):
    calls.append(command)
    output = Path(command[command.index("-o") + 1])
    replace = output.stem == options.get("replace") and output.exists()
    if replace:
        replacement = output.with_suffix(".replacement")
        replacement.write_bytes(b"replacement")
        replacement.replace(output)
    contents = b"different rival image" if replace and options.get("change_image") else b"deterministic mock image"
    output.write_bytes(contents)
    if options.get("failed_link"):
        return 7.0, 1, False, "expected link failure"
    return 1.0, 0, True, ""
def output_space(path, *, pending_bytes=0):
    if pending_bytes and options.get("low_space"):
        raise RuntimeError("pending output would consume the reserve")
    return {}
def quiet_host():
    if options.get("busy"):
        raise RuntimeError("host remained busy")
    return 0.25
with (
    patch.object(sys, "argv", argv),
    patch.object(article, "assert_no_compilers"),
    patch.object(article, "assert_quiet_host", side_effect=quiet_host),
    patch.object(article, "assert_output_space", side_effect=output_space),
    patch.object(article, "captured_flavor", return_value=("ld", [])),
    patch.object(article, "validate_icf_support", side_effect=lambda binary, _env: {
        "status": "unsupported" if binary.name in options.get("unsupported", []) else "passed"}),
    patch.object(article.subprocess, "check_output", return_value="ext4\n"),
    patch.object(article.subprocess, "run", side_effect=run),
    patch.object(article, "run", side_effect=run),
    patch.object(article, "dynamic_exports", side_effect=export_sets),
    patch.object(article, "elf_identity", return_value={"class": 2, "type": 3, "machine": 62},
                 side_effect=options.get("identities")),
    patch.object(article, "runtime_environment", return_value={}),
    patch.object(article, "smoke", return_value={"status": "passed"}),
    redirect_stdout(sys.stderr),
):
    failure = None
    try:
        article.main()
    except (AssertionError, RuntimeError) as error:
        failure = [type(error).__name__, str(error)]
result = {"failure": failure, "calls": calls}
"#,
            json!({"root": root, "name": name, "config": config}),
        );
        for call in calls(&result) {
            assert_eq!(&call.as_array().unwrap()[1..3], [json!("--no-gc-sections"), json!("@rsp")]);
        }
        result
    }

    fn report_path(&self, name: &str) -> PathBuf {
        self.root.path().join(name).join("test.json")
    }

    fn report(&self, name: &str) -> Value {
        serde_json::from_slice(&fs::read(self.report_path(name)).unwrap()).unwrap()
    }
}

fn assert_failure(result: &Value, kind: &str, message: &str) {
    assert_eq!(result["failure"][0], kind, "{result}");
    assert!(result["failure"][1].as_str().unwrap().contains(message), "{result}");
}

fn calls(result: &Value) -> &[Value] {
    result["calls"].as_array().unwrap()
}

fn assert_complete(result: &Value) {
    assert_eq!(result["failure"], Value::Null, "{result}");
}

#[test]
#[ignore = "requires managed Python"]
fn export_receipt_matches_the_exact_encoded_sequence() {
    let case = Case::new();
    let receipt = evaluate(
        r#"
from hashlib import sha256
from pathlib import Path
source = Path(data).read_bytes()
article = load_script("bench-article.py")
result = [article.export_receipt(json.loads(source))["sha256"], sha256(source).hexdigest()]
"#,
        json!(case.root.path().join("exports.json")),
    );
    assert_eq!(receipt[0], receipt[1]);
}

#[test]
#[ignore = "requires managed Python"]
fn compact_report_keeps_export_runtime_and_image_evidence() {
    let case = Case::new();
    assert_complete(&case.run("equal", json!({})));
    let report = case.report("equal");
    assert_eq!(report["complete"], true);
    assert_eq!(report["configuration"]["gc_sections_default"], false);
    let cell = &report["cells"][0];
    let samples = cell["samples"].as_array().unwrap();
    assert_eq!(samples.len(), 8);
    assert!(samples.iter().all(|sample| sample["busy_cores_before"] == 0.25));
    let validation = &cell["validation"];
    assert_eq!(validation["base"]["exports"], validation["candidate"]["exports"]);
    assert_eq!(validation["base"]["exports"]["count"], EXPORT_COUNT);
    assert_eq!(validation["candidate"]["runtime"]["status"], "passed");
    assert_eq!(cell["output_bytes"], json!({"base": 24, "candidate": 24}));
    assert!(fs::metadata(case.report_path("equal")).unwrap().len() < 10_000);

    let result = case.run("mismatch", json!({"changed_export": true}));
    assert_failure(&result, "AssertionError", "export mismatch");
}

#[test]
#[ignore = "requires managed Python"]
fn reference_sets_required_exports_and_preserves_argv_zero() {
    let case = Case::new();
    let result = case.run("reference-extra", json!({"reference": true, "extra_base_export": true}));
    assert_complete(&result);
    assert_eq!(calls(&result).len(), 9);
    assert_eq!(calls(&result)[0][0], json!(case.root.path().join("ld.lld")));
    let report = case.report("reference-extra");
    let cell = &report["cells"][0];
    assert_eq!(cell["samples"].as_array().unwrap().len(), 8);
    assert_eq!(cell["reference_validation"]["required_exports"]["count"], 3);
    for validation in cell["validation"].as_object().unwrap().values() {
        assert_eq!(validation["missing_required_exports"], json!([]));
    }
    assert_ne!(cell["validation"]["base"]["exports"], cell["validation"]["candidate"]["exports"]);
    assert_complete(&case.run("wild-policy", json!({"control": "wild", "reference": true})));

    let result = case.run("reference-missing", json!({"reference": true, "missing_required": true}));
    assert_failure(&result, "AssertionError", "required reference exports missing");
    assert_eq!(calls(&result).len(), 3);
}

#[test]
#[ignore = "requires managed Python"]
fn required_icf_is_checked_for_every_linker_before_linking() {
    let case = Case::new();
    let result = case.run("icf-supported", json!({"response": "--icf=all"}));
    assert_complete(&result);
    let report = case.report("icf-supported");
    assert_eq!(report["complete"], true);
    assert_eq!(report["cells"][0]["samples"].as_array().unwrap().len(), 8);

    for (i, options) in ["--icf=all", "--icf=none --icf=all", "--icf all"].into_iter().enumerate() {
        let name = format!("icf-blocked-{i}");
        let result = case.run(&name, json!({"response": options, "unsupported": ["base"]}));
        assert_failure(&result, "RuntimeError", "--icf=all unsupported by base");
        let report = case.report(&name);
        assert_eq!(report["complete"], false);
        assert_eq!(report["cells"], json!([]));
        assert_eq!(report["ineligible_workload"]["unsupported_features"], json!({"base": ["--icf=all"]}));
        assert!(calls(&result).is_empty());
    }
    for (binary, role) in [("candidate", "candidate"), ("ld.lld", "reference")] {
        let result = case.run(
            &format!("icf-blocked-{role}"),
            json!({"reference": true, "response": "--icf=all", "unsupported": [binary]}),
        );
        assert_failure(&result, "RuntimeError", &format!("unsupported by {role}"));
        assert!(calls(&result).is_empty());
    }

    for (name, response) in
        [("icf-disabled-last", "--icf=all --icf=none"), ("icf-option-in-path", "'-Map=contains--icf=all'")]
    {
        assert_complete(&case.run(name, json!({"response": response, "unsupported": ["base", "candidate"]})));
    }
}

#[test]
#[ignore = "requires managed Python"]
fn reference_output_reserves_space_and_defines_required_elf_identity() {
    let case = Case::new();
    let result = case.run("output-reserve", json!({"reference": true, "low_space": true}));
    assert_failure(&result, "RuntimeError", "pending output");
    assert_eq!(calls(&result).len(), 1);
    let result = case.run(
        "wrong-identity",
        json!({"reference": true, "identities": [
            {"class": 2, "type": 3, "machine": 62}, {"class": 1, "type": 3, "machine": 62}
        ]}),
    );
    assert_failure(&result, "AssertionError", "ELF identity mismatch");
}

#[test]
#[ignore = "requires managed Python"]
fn rival_inode_replacement_is_reported_and_must_preserve_output_bytes() {
    let case = Case::new();
    let config = json!({"mode": "reuse", "control": "mold", "replace": "base"});
    assert_complete(&case.run("rival-reuse", config.clone()));
    let report = case.report("rival-reuse");
    assert_eq!(report["complete"], true);
    assert!(report.get("incomplete_cell").is_none());
    assert_eq!(report["harness_sha256"].as_str().unwrap().len(), 64);
    let cell = &report["cells"][0];
    assert_eq!(cell["inode_replacements"], json!({"base": 3, "candidate": 0}));
    assert_eq!(cell["inode_retention_required"], json!(["candidate"]));
    assert_eq!(cell["reuse_inode_check"], false);
    for sample in cell["samples"].as_array().unwrap() {
        assert_eq!(sample["output_existed_before"], sample["round"].as_i64().unwrap() >= 0);
    }
    let mut changing = config;
    changing["change_image"] = json!(true);
    let result = case.run("changing-rival", changing);
    assert_failure(&result, "AssertionError", "nondeterministic output");
    let report = case.report("changing-rival");
    assert_eq!(report["complete"], false);
    assert_eq!(report["cells"], json!([]));
}

#[test]
#[ignore = "requires managed Python"]
fn required_inode_retention_records_incomplete_evidence_on_failure() {
    let case = Case::new();
    for (name, control, arm) in [("source-replacement", "bald", "base"), ("bald-replacement", "mold", "candidate")] {
        let result = case.run(name, json!({"mode": "reuse", "control": control, "replace": arm}));
        assert_failure(&result, "AssertionError", "output inode was not reused");
        let report = case.report(name);
        assert_eq!(report["complete"], false);
        assert_eq!(report["cells"], json!([]));
        let pending = &report["incomplete_cell"];
        assert_eq!(pending["validation_pending"], true);
        let samples = pending["samples"].as_array().unwrap();
        assert!(samples.len() >= 3);
        assert_eq!(samples.last().unwrap()["arm"], arm);
        assert_eq!(samples.last().unwrap()["round"], 0);
        assert_ne!(pending["last_link"]["output_identity"], pending["previous_identities"][arm]);
        assert!(pending.get("base_over_candidate").is_none());
    }
}

#[test]
#[ignore = "requires managed Python"]
fn busy_hosts_and_failed_links_cannot_be_scored() {
    let case = Case::new();
    let busy = case.run("busy-host", json!({"busy": true}));
    assert_failure(&busy, "RuntimeError", "host remained busy");
    for call in calls(&busy) {
        let argv = call.as_array().unwrap();
        let index = argv.iter().position(|arg| arg == "-o").unwrap();
        assert!(argv[index + 1].as_str().unwrap().contains("reference"));
    }
    let failure = case.run("link-failure", json!({"failed_link": true}));
    assert_failure(&failure, "AssertionError", "expected link failure");
    let report = case.report("link-failure");
    assert_eq!(report["complete"], false);
    assert_eq!(report["cells"], json!([]));
    assert_eq!(
        report["incomplete_cell"]["samples"],
        json!([{
            "arm": "base", "round": -1, "ms": 7.0, "output_existed_before": false, "busy_cores_before": 0.25
        }])
    );
    assert_eq!(report["incomplete_cell"]["last_link"]["exit_code"], 1);
}
