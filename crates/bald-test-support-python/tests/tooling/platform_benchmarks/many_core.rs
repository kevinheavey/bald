use std::fs;

use serde_json::{Value, json};

use super::super::evaluate;

fn sample(instructions: f64, elapsed: f64) -> Value {
    json!({"elapsed_seconds": vec![elapsed; 12], "instructions": vec![instructions; 12],
        "median_elapsed_seconds": elapsed, "median_instructions": instructions,
        "counter_running_percent": vec![100.0; 12], "max_rss_kib": vec![10.0; 3]})
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn topology_separates_physical_smt_and_automatic_widths() {
    let row = |cpu, core, socket| json!({"cpu": cpu, "core": core, "socket": socket});
    let dense: Vec<_> = (0..96).map(|i| row(i, i % 48, 0)).collect();
    let sparse = [row(2, 0, 0), row(6, 0, 1), row(10, 0, 0), row(14, 1, 1)];
    let no_smt: Vec<_> = (0..8).map(|i| row(i, i, 0)).collect();
    let result = evaluate(
        r#"bench = load_script("bench-many-core.py", "scaling")
result = [bench.configurations(topology) for topology in data]"#,
        json!([dense, sparse, no_smt]),
    );
    let widths = |rows: &Value| -> Vec<u64> {
        rows.as_array().unwrap().iter().map(|row| row["threads"].as_u64().unwrap()).collect()
    };
    assert_eq!(widths(&result[0]), [1, 4, 8, 16, 32, 48, 96, 0]);
    for config in &result[0].as_array().unwrap()[..6] {
        assert_eq!(config["affinity"], json!((0..48).collect::<Vec<_>>()));
        assert_eq!(config["policy"], "matched-physical");
    }
    assert_eq!(result[0][6]["policy"], "matched-smt");
    assert_eq!(result[0][7]["policy"], "automatic");
    assert_eq!(result[0][7]["affinity"], json!((0..96).collect::<Vec<_>>()));
    assert_eq!(widths(&result[1]), [1, 3, 4, 0]);
    assert_eq!(result[1][0]["affinity"], json!([2, 6, 14]));
    assert_eq!(result[1][2]["affinity"], json!([2, 6, 10, 14]));
    assert_eq!(widths(&result[2]), [1, 4, 8, 0]);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn rejects_incomplete_arm_commands_or_grid_widths() {
    let result = evaluate(
        r#"bench = load_script("bench-many-core.py", "scaling")
manifest, arms, complete = data
def error(fn, *args):
    try:
        fn(*args)
    except ValueError as e:
        return str(e)
result = [error(bench.validate_commands, "wasm", m, a) for m, a in [
    (manifest, arms),
    (manifest, dict(arms, mold={"command": ["mold"]})),
    (manifest, dict(arms, bald={"command": ["bald", "--threads=8"]})),
    (dict(manifest, environment={"BALD_THREADS": "8"}), arms),
]]
result += [error(bench.validate_cells, cells, ["one", "two"], 32)
           for cells in (complete, complete[:1], complete + complete[:1], [dict(complete[0], threads=16), complete[1]])]"#,
        json!([
            {"cases": [{"name": "tiny", "arguments": {"bald": ["--threads={threads}"], "wild": ["--threads={threads}"]}}]},
            {"bald": {"command": ["bald"]}, "wild": {"command": ["wild"]}},
            [{"case": "one", "threads": 32}, {"case": "two", "threads": 32}],
        ]),
    );
    for (value, expected) in result.as_array().unwrap().iter().zip([
        None,
        Some("no command"),
        Some("placeholder"),
        Some("policy"),
        None,
        Some("coverage"),
        Some("coverage"),
        Some("coverage"),
    ]) {
        match expected {
            Some(text) => assert!(value.as_str().is_some_and(|message| message.contains(text)), "{value}: {text}"),
            None => assert!(value.is_null(), "{value}"),
        }
    }
    assert_eq!(result.as_array().unwrap().len(), 8);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn validates_both_counter_families_and_rejects_partial_evidence() {
    let result = evaluate(
        r#"bench = load_script("bench-many-core.py", "scaling")
value = data
inclusive = dict(value, total_instructions=[150.]*12, median_total_instructions=150.,
                 total_counter_running_percent=[100.]*12)
cases = [value, inclusive, dict(inclusive, total_instructions=[150.]*11),
         dict(inclusive, median_total_instructions=149.), dict(inclusive, total_counter_running_percent=[98.]*12),
         dict(value, median_total_instructions=150.), dict(value, elapsed_seconds=[1.]*11),
         dict(value, instructions=[float("nan")]*12), dict(value, median_elapsed_seconds=2.),
         dict(value, counter_running_percent=[98.]*12), dict(value, max_rss_kib=[])]
def validate(row):
    try:
        bench.validate_samples(row, 12)
    except ValueError:
        return False
    return True
result = [validate(row) for row in cases]"#,
        sample(100.0, 1.0),
    );
    assert_eq!(result, json!([true, true, false, false, false, false, false, false, false, false, false]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn failed_guards_keep_complete_grids_and_incomplete_grids_are_rejected() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let mut before = sample(100.0, 2.0);
    let mut after = sample(104.0, 1.0);
    before["output_sha256"] = json!("same-output");
    after["output_sha256"] = json!("same-output");
    let configs: Vec<_> = [1, 4]
        .into_iter()
        .map(|width| {
            let name = format!("t{width}");
            let cell = json!({"case": "one", "threads": width, "results": {"bald": after, "before": before}});
            let report = json!({"status": "failed", "failures": ["instruction guard exceeded"],
            "arms": ["bald", "before"], "identities": {}, "affinity": [0,1,2,3],
            "passes": {"primary": {"cells": [cell]}, "confirmation": {"cells": [cell]}}});
            fs::create_dir(root.join(&name)).unwrap();
            fs::write(root.join(&name).join("report.json"), serde_json::to_vec(&report).unwrap()).unwrap();
            json!({"name": name, "threads": width, "affinity": [0,1,2,3], "policy": "matched-physical"})
        })
        .collect();
    let inspect = r#"from pathlib import Path
bench = load_script("bench-many-core.py", "scaling")
root, configs = data
try:
    report = bench.inspect_reports(Path(root), "riscv", {"cases": [{"name": "one"}]}, configs, 12, 12)
except (ValueError, AssertionError) as e:
    result = type(e).__name__
else:
    result = [report, bench.markdown(report)]"#;
    let report = evaluate(inspect, json!([root, configs]));
    assert_eq!(report[0]["status"], "failed");
    assert_eq!(report[0]["cells_per_pass"], 2);
    assert_eq!(report[0]["failures"].as_array().unwrap().len(), 2);
    let classes: Vec<_> =
        report[0]["comparisons"].as_array().unwrap().iter().map(|row| &row["classification"]).collect();
    assert_eq!(classes, ["win", "win"]);
    assert!(report[1].as_str().unwrap().contains("Qualification failed"));
    let final_report = root.join("t4/report.json");
    let mut incomplete: Value = serde_json::from_slice(&fs::read(&final_report).unwrap()).unwrap();
    incomplete["passes"]["confirmation"]["cells"] = json!([]);
    fs::write(final_report, serde_json::to_vec(&incomplete).unwrap()).unwrap();
    let error = evaluate(inspect, json!([root, configs]));
    assert!(matches!(error.as_str(), Some("ValueError" | "AssertionError")), "{error}");
}
