use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{contains, errors, list, machine_images, mold, object, text, workloads};

const CELLS: usize = 84;
const WARMUPS: usize = 21 * 2;
// Each of three A/A workloads has one warmup per arm and two samples per round.
const AA_LINKS: usize = 3 * (2 + 8 * 2);

struct Matrix {
    code: u64,
    report: Value,
    commands: Vec<(String, Vec<String>)>,
    traced: u64,
    rival: String,
}

fn fixture(options: Value) -> Matrix {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let inputs = root.join("inputs");
    for workload in workloads() {
        let dir = inputs.join(workload);
        fs::create_dir_all(&dir).unwrap();
        let rsp = if workload.starts_with("chrome-") { "--icf=all\ninput.o\n" } else { "-z\nrelro\ninput.o\n" };
        fs::write(dir.join("rsp"), rsp).unwrap();
    }
    let result = mold(
        r#"
    root = Path(data["root"])
    options = data["options"]
    images = {name: bytes(value) for name, value in data["images"].items()}
    report_path = root / "report.json"
    ratio = options.get("ratio", [2.0, 1.9, 2.1])
    aa_ratio = options.get("aa_ratio", [1.0, 0.999, 1.001])
    failing = options.get("failing")
    late = options.get("late_failure_arm")
    seen, inherited, traced = [], [], []
    inputs = root / "inputs"
    measuring_aa = False

    def output_of(command):
        return Path(command[command.index("-o") + 1])

    def link(command, **kwargs):
        cwd = kwargs.get("cwd")
        output = output_of(command)
        arm = output.stem.split(".")[0]
        fail_arm = options.get("failing_arm")
        if cwd and cwd.name == failing and late is None and (fail_arm is None or arm == fail_arm):
            raise subprocess.CalledProcessError(1, command, stderr=b"unsupported input")
        if options.get("fresh_isolation"):
            inherited.extend(str(path) for path in output.parent.glob("*.out") if path != output)
        atomic = options.get("atomic")
        pending = output.with_suffix(".new") if atomic else output
        pending.write_bytes(images["arm64" if cwd and cwd.name.endswith("arm64") else "x64"])
        if atomic:
            pending.replace(output)
        return subprocess.CompletedProcess(command, 0)

    def trace(command, **kwargs):
        traced.append(command)
        link(command, **kwargs)
        kwargs["trace"].write_text("trace")
        return 0, "", [kwargs["cwd"] / "rsp"]

    def measure(command, **kwargs):
        global measuring_aa
        output = output_of(command)
        measuring_aa = any(part.startswith("aa-") for part in output.parts)
        seen.append([kwargs["cwd"].name, list(command)])
        if late == output.stem and kwargs["cwd"].name == failing and output.suffix == ".out" and not measuring_aa:
            raise RuntimeError("measured rival failure")
        link(command, **kwargs)
        return 1.0, 0, True, ""

    argv = ["bench", "--inputs", str(inputs), "--bald", sys.executable,
            "--rival", "mold=" + sys.executable, "--reference", sys.executable,
            "--output-root", str(root), "--json", str(report_path),
            "--require-wins", *options.get("extra", [])]
    if options.get("wild"):
        argv += ["--rival", "wild=" + sys.executable]
    replacements = {
        "verify_inventory": lambda *args: "pinned",
        "runtime_environment": lambda *args: {},
        "trace_command_inputs": trace,
        "dynamic_exports": lambda *args: {"exported"},
        "smoke": lambda *args: {"status": "passed"},
        "run": measure,
        "assert_no_compilers": lambda: None,
        "assert_output_space": lambda *args: {},
        "validate_crel_support": lambda *args: {"status": "passed"},
        "validate_icf_support": lambda *args: {"status": "passed"},
        "output_controls": lambda *args: {},
        "paired_ratio": lambda *args, **kwargs: (aa_ratio if measuring_aa else ratio),
        "one_sided_p": lambda *args, **kwargs: {
            "win": options.get("win_p", 0.0) if ratio[1] > 1.01 else 1.0,
            "loss": 0.0 if ratio[2] < 0.99 else 1.0,
        },
        "wait_for_quiet_host": lambda *args, **kwargs: 0.0,
        "busy_cores": lambda *args, **kwargs: 0.0,
    }
    with contextlib.ExitStack() as stack:
        for name, replacement in replacements.items():
            stack.enter_context(patch.object(runner, name, replacement))
        stack.enter_context(patch.object(runner.subprocess, "run", side_effect=link))
        stack.enter_context(patch.object(runner.subprocess, "check_output", return_value="ext4\n"))
        stack.enter_context(patch.object(sys, "argv", argv))
        stack.enter_context(contextlib.redirect_stdout(io.StringIO()))
        code = runner.main()
        trace_count = len(traced)
        if options.get("resume"):
            argv.append("--resume")
            seen.clear()
            code = runner.main()
        if options.get("rerun"):
            traced.clear()
            code = runner.main()
            trace_count = len(traced)
    result = {"code": code, "report": json.loads(report_path.read_text()), "seen": seen,
              "traced": trace_count, "rival": sys.executable, "inherited": inherited}
"#,
        json!({"root": root, "images": machine_images(), "options": options}),
    );
    assert_eq!(result["inherited"], json!([]), "fresh arms inherited rival images");
    let commands: Vec<(String, Vec<String>)> = serde_json::from_value(result["seen"].clone()).unwrap();
    assert!(commands.iter().all(|(_, command)| command.iter().any(|arg| arg == "@rsp")));
    Matrix {
        code: result["code"].as_u64().unwrap(),
        report: result["report"].clone(),
        commands,
        traced: result["traced"].as_u64().unwrap(),
        rival: text(&result["rival"]).into(),
    }
}

fn resume(current: &Value, versions: &[(Value, Value)]) -> Value {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("resumes.json");
    fs::write(&path, serde_json::to_vec(&json!({"current": current, "versions": versions})).unwrap()).unwrap();
    mold(
        r#"
    records = json.loads(Path(data).read_text())
    def restore(previous, overrides):
        current = dict(records["current"], **overrides)
        try:
            return runner.resume_report(previous, current)
        except RuntimeError as error:
            return str(error)
    result = [restore(previous, overrides) for previous, overrides in records["versions"]]
"#,
        json!(path),
    )
}

fn basename(path: &str) -> &str {
    Path::new(path).file_name().unwrap().to_str().unwrap()
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn full_matrix_uses_captured_linker_flavors_and_balances_four_cells_per_workload() {
    let run = fixture(json!({}));
    let report = &run.report;
    assert_eq!(run.code, 0);
    assert_eq!(report["complete"], true);
    assert_eq!(report["all_wins"], true);
    assert_eq!(report["expected_cells"], CELLS);
    assert_eq!(report["family"]["wins"], CELLS);
    assert_eq!(object(&report["aa_control"]).len(), 3);
    assert_eq!(run.commands.len(), CELLS * 2 * 4 + WARMUPS + AA_LINKS);
    assert_eq!(run.traced, WARMUPS as u64);

    let names: BTreeSet<_> = workloads().iter().map(String::as_str).collect();
    let chrome: BTreeSet<_> = names.iter().copied().filter(|name| name.starts_with("chrome-")).collect();
    let observed: BTreeSet<_> = run.commands.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(observed, names);
    let as_lld: BTreeSet<_> =
        run.commands.iter().filter(|(_, cmd)| basename(&cmd[0]) == "ld.lld").map(|(name, _)| name.as_str()).collect();
    assert_eq!(as_lld, chrome);

    let cells = list(&report["cells"]);
    assert_eq!(cells.len(), CELLS);
    assert!(cells.iter().all(|cell| cell["early_stop_round"] == 4));
    let sample_rounds =
        || cells.iter().flat_map(|cell| list(&cell["samples"])).map(|sample| sample["round"].as_i64().unwrap());
    assert_eq!(sample_rounds().filter(|round| *round == -1).count(), WARMUPS);
    assert_eq!(sample_rounds().filter(|round| *round >= 0).count(), CELLS * 2 * 4);
    let stale = object(&report["stale_output_validation"]);
    assert_eq!(stale.len(), WARMUPS);
    assert!(stale.values().all(|value| value["poisoned_reuse"] == "passed"));
    assert_eq!(cells.iter().filter(|cell| cell["validation"]["bald"].get("same_bytes_as").is_some()).count(), 21 * 3);
    for workload in names {
        let prefix = format!("{workload}.");
        assert_eq!(cells.iter().filter(|cell| text(&cell["key"]).starts_with(&prefix)).count(), 4, "{workload}");
    }
    for cell in cells {
        let bald = text(&cell["commands"]["bald"][0]);
        if text(&cell["key"]).starts_with("chrome-") {
            assert_eq!(basename(bald), "ld.lld");
        } else {
            assert_eq!(bald, text(&report["binaries"]["bald"]["path"]));
        }
        assert_eq!(cell["commands"]["mold"][0], run.rival);
    }
    let flavors = object(&report["linker_flavors"]);
    let lld_flavors: BTreeSet<_> =
        flavors.iter().filter(|(_, value)| value["flavor"] == "ld.lld").map(|(name, _)| name.as_str()).collect();
    assert_eq!(lld_flavors, chrome);
    assert_eq!(flavors["chrome-release-arm64"]["evidence"], json!(["--icf="]));
    let seeds: Vec<_> =
        cells.iter().filter_map(|cell| cell.get("seed_links")).flat_map(|seeds| object(seeds).values()).collect();
    assert_eq!(seeds.len(), WARMUPS);
    assert!(seeds.iter().all(|seed| seed["scored"] == false));
    let mismatch = resume(report, &[(json!({"schema": "bald.other", "cells": cells}), json!({}))]);
    contains(&mismatch[0], "schema changed");
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn an_explicit_bald_driver_applies_to_matrix_and_control_links() {
    let run = fixture(json!({"extra": ["--bald-flavor", "ld.lld"]}));
    assert_eq!(run.code, 0);
    assert_eq!(run.report["bald_flavor"], "ld.lld");
    assert!(object(&run.report["linker_flavors"]).values().all(|value| value["flavor"] == "ld.lld"));
    assert!(
        run.commands
            .iter()
            .filter(|(_, command)| command[0] != run.rival)
            .all(|(_, command)| basename(&command[0]) == "ld.lld")
    );
    let mut previous = run.report.clone();
    previous["bald_flavor"] = json!("auto");
    contains(&resume(&run.report, &[(previous, json!({}))])[0], "bald_flavor changed");
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn fixed_rounds_run_every_pair_and_resume_preserves_stopping_and_control_settings() {
    let controls = fixture(json!({"extra": ["--aa-rounds", "12"]}));
    let report = &controls.report;
    assert_eq!(controls.code, 0);
    assert_eq!(report["aa_qualified"], true);
    assert_eq!(report["aa_rounds"], 12);
    assert!(object(&report["aa_control"]).values().all(|control| control["rounds"] == 12));
    assert_eq!(controls.commands.len(), CELLS * 2 * 4 + WARMUPS + 3 * (2 + 12 * 2));
    let mut previous = report.clone();
    previous["aa_rounds"] = json!(8);
    contains(&resume(report, &[(previous, json!({}))])[0], "aa_rounds changed");

    let fixed = fixture(json!({"extra": ["--fixed-rounds", "24"]}));
    let report = &fixed.report;
    assert_eq!(fixed.code, 0);
    assert_eq!(report["rounds"], 24);
    assert_eq!(report["interim_alpha"], json!({}));
    assert_eq!(report["final_alpha"], 0.05);
    assert_eq!(fixed.commands.len(), CELLS * 2 * 24 + WARMUPS + AA_LINKS);
    assert!(list(&report["cells"]).iter().all(|cell| cell.get("early_stop_round").is_none()));
    let mut longer = report.clone();
    longer["rounds"] = json!(48);
    let mut early = report.clone();
    early["interim_alpha"] = json!({"4": 0.005});
    errors(&resume(report, &[(longer, json!({})), (early, json!({}))]), &["rounds changed", "interim_alpha changed"]);
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn benchmark_win_gate_requires_an_equivalent_control_and_adjusted_wins() {
    for ratio in [[1.0, 0.98, 1.02], [1.03, 1.02, 1.04]] {
        let run = fixture(json!({"aa_ratio": ratio}));
        assert_eq!(run.code, 2);
        assert_eq!(run.report["complete"], true);
        assert_eq!(run.report["family"]["wins"], CELLS);
        assert_eq!(run.report["aa_qualified"], false);
        assert_eq!(run.report["all_wins"], false);
    }
    let adjusted = fixture(json!({"win_p": 0.01}));
    assert_eq!(adjusted.code, 2);
    assert_eq!(adjusted.report["aa_qualified"], true);
    let comparisons = list(&adjusted.report["cells"]).iter().flat_map(|cell| object(&cell["rival_over_bald"]).values());
    assert!(comparisons.into_iter().all(|value| value["verdict"] == "win"));
    assert_eq!(adjusted.report["family"]["wins"], 0);
    assert_eq!(adjusted.report["all_wins"], false);
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn resume_keeps_scored_cells_and_rejects_changed_binaries_and_incomplete_samples() {
    let run = fixture(json!({}));
    let report = &run.report;
    let mut previous = report.clone();
    previous["cells"].as_array_mut().unwrap().push(json!({"key": "unfinished", "rival_over_bald": {}}));
    previous["failures"] = json!({"firefox-debug": "old check failed"});

    let mut binaries = report["binaries"].clone();
    binaries["bald"]["sha256"] = json!("different");
    let mut missing = report.clone();
    missing["cells"][0]["samples"].as_array_mut().unwrap().pop().unwrap();
    let result =
        resume(report, &[(previous, json!({})), (report.clone(), json!({"binaries": binaries})), (missing, json!({}))]);
    let resumed = &result[0];
    assert_eq!(list(&resumed["cells"]).len(), CELLS);
    assert_eq!(resumed["complete"], false);
    assert_eq!(resumed["failures"], json!({}));
    assert!(list(&resumed["resumed_runs"]).last().unwrap()["previous_failures"].get("firefox-debug").is_some());
    contains(&result[1], "binaries changed");
    contains(&result[2], "incomplete samples");
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn workload_selection_reports_exclusions_and_storage_scope() {
    let excluded = fixture(json!({"extra": ["--exclude-workload", "tensorflow-debug"]}));
    assert_eq!(excluded.code, 0);
    assert_eq!(excluded.report["complete"], true);
    assert_eq!(excluded.report["excluded_workloads"], json!(["tensorflow-debug"]));
    assert_eq!(excluded.report["expected_cells"], 80);
    assert!(!list(&excluded.report["cells"]).iter().any(|cell| text(&cell["key"]).starts_with("tensorflow-debug.")));

    let subset = fixture(json!({"extra": ["--workload", "clang-release", "--minimum-output-free-gib", "2"]}));
    assert_eq!(subset.code, 0);
    assert_eq!(subset.report["input_inventory_workloads"], json!(["clang-release"]));
    assert_eq!(subset.report["expected_cells"], 4);
    assert_eq!(subset.report["minimum_output_free_gib"], 2.0);
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn fresh_links_remove_outputs_and_reuse_links_record_atomic_replacement() {
    let fresh = fixture(
        json!({"extra": ["--workload", "tensorflow-debug", "--case", "fresh.no-fork"], "fresh_isolation": true}),
    );
    assert_eq!(fresh.code, 0);
    contains(&fresh.report["fresh_output_lifecycle"], "unlink after each");

    let reused = fixture(json!({"atomic": true}));
    assert_eq!(reused.code, 0);
    assert_eq!(reused.report["complete"], true);
    for cell in list(&reused.report["cells"]) {
        let count = if text(&cell["key"]).contains(".reuse.") { 4 } else { 0 };
        assert_eq!(cell["inode_replacements"], json!({"bald": count, "mold": count}), "{}", cell["key"]);
    }
}

fn rival_failures(failing_arm: Option<&str>, late_failure_arm: Option<&str>, resume: bool) -> Matrix {
    fixture(json!({
        "wild": true, "extra": ["--fixed-rounds", "12", "--isolate-rival-failures"],
        "failing": "blender-debug", "failing_arm": failing_arm, "late_failure_arm": late_failure_arm, "resume": resume,
    }))
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn untimed_rival_failure_preserves_other_arms_controls_and_balanced_orders() {
    let run = rival_failures(Some("wild"), None, false);
    let report = &run.report;
    assert_eq!(run.code, 2);
    assert_eq!(report["complete"], true);
    assert_eq!(report["aa_qualified"], true);
    assert_eq!(report["all_wins"], false);
    assert_eq!(report["failures"], json!({}));
    assert_eq!(report["family"]["unqualified"], 4);
    let cells: Vec<_> =
        list(&report["cells"]).iter().filter(|cell| text(&cell["key"]).starts_with("blender-debug.")).collect();
    assert_eq!(cells.len(), 4);
    for cell in cells {
        let medians = object(&cell["median_ms"]);
        assert_eq!(medians.keys().map(String::as_str).collect::<BTreeSet<_>>(), BTreeSet::from(["bald", "mold"]));
        assert_eq!(cell["rival_over_bald"]["wild"]["family_verdict"], "unqualified");
        assert_eq!(cell["rival_over_bald"]["mold"]["family_verdict"], "win");
        let samples = list(&cell["samples"]);
        assert!(!samples.iter().any(|row| row["arm"] == "wild"));
        assert_eq!(samples.iter().filter(|row| row["round"].as_i64().unwrap() >= 0).count(), 24);
        let orders = list(&cell["orders"]);
        assert!(
            orders
                .iter()
                .all(|order| list(order).iter().map(text).collect::<BTreeSet<_>>() == BTreeSet::from(["bald", "mold"]))
        );
        for arm in ["bald", "mold"] {
            let first = orders[orders.len() - 12..].iter().filter(|order| order[0] == arm).count();
            assert_eq!(first, 6, "{arm} in {}", cell["key"]);
        }
    }
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn isolation_does_not_discard_bald_or_scored_rival_failures() {
    for (early, late) in [(Some("bald"), None), (None, Some("wild"))] {
        let run = rival_failures(early, late, false);
        assert_eq!(run.code, 2);
        assert_eq!(run.report["complete"], false);
        assert_eq!(run.report["all_wins"], false);
        assert!(run.report["failures"].get("blender-debug").is_some());
    }
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn isolated_cells_resume_without_retrying_rejected_rivals() {
    let run = rival_failures(Some("wild"), None, true);
    let report = &run.report;
    assert_eq!(run.code, 2);
    assert!(run.commands.is_empty());
    assert_eq!(list(&report["cells"]).len(), CELLS);
    assert_eq!(report["aa_qualified"], true);
    let mut disabled = report.clone();
    disabled["isolate_rival_failures"] = json!(false);
    let mut tampered = report.clone();
    let cell = tampered["cells"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|cell| text(&cell["key"]).starts_with("blender-debug."))
        .unwrap();
    cell["samples"].as_array_mut().unwrap().push(json!({"round": 0, "arm": "wild", "ms": 0.1}));
    errors(
        &resume(report, &[(disabled, json!({})), (tampered, json!({}))]),
        &["isolate_rival_failures changed", "rejected after measured samples"],
    );
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn completed_runs_resume_without_links_and_unchanged_binaries_reuse_setup_checks() {
    let resumed = fixture(json!({"resume": true}));
    assert_eq!(resumed.code, 0);
    assert_eq!(resumed.report["complete"], true);
    assert_eq!(list(&resumed.report["cells"]).len(), CELLS);
    assert!(resumed.commands.is_empty());

    let reused = fixture(json!({"rerun": true}));
    assert_eq!(reused.code, 0);
    assert_eq!(reused.traced, 0);
    assert!(object(&reused.report["stale_output_validation"]).values().all(|value| value["cached"] == true));
}

#[test]
#[ignore = "requires managed Python and the Mold benchmark harness"]
fn failed_workloads_are_recorded_and_close_cells_run_every_round() {
    let names = workloads();
    let failure = fixture(json!({"failing": &names[0]}));
    assert_eq!(failure.code, 2);
    assert_eq!(failure.report["complete"], false);
    assert_eq!(failure.report["all_wins"], false);
    contains(&failure.report["failures"][&names[0]], "unsupported input");
    assert_eq!(failure.commands.iter().map(|(name, _)| name).collect::<BTreeSet<_>>(), names[1..].iter().collect());

    let close = fixture(json!({"ratio": [1.0, 0.9, 1.1]}));
    assert_eq!(close.code, 2);
    assert_eq!(close.report["complete"], true);
    assert_eq!(close.report["all_wins"], false);
    assert!(list(&close.report["cells"]).iter().all(|cell| cell.get("early_stop_round").is_none()));
    assert_eq!(close.commands.len(), CELLS * 2 * 12 + WARMUPS + AA_LINKS);
}
