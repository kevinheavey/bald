use serde_json::{Value, json};

use super::super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn guards_compare_total_work_and_reject_missing_or_unreliable_counters() {
    let row = json!({"counter_running_percent": [100.0], "median_instructions": 100,
        "total_counter_running_percent": [100.0], "median_total_instructions": 1000, "output_bytes": 50});
    let result = evaluate(
        r#"from wasm_measure import regressions
old = data
shifted = dict(old, median_instructions=500, median_total_instructions=300)
incomplete = {k: v for k, v in old.items() if "total" not in k}
cases = [(old, shifted), (old, dict(shifted, median_total_instructions=1031))]
cases += [(old, dict(shifted, total_counter_running_percent=counters))
          for counters in ([], [98.0], [float("nan")])]
cases += [(incomplete, old), (old, incomplete)]
result = [bool(regressions({"x": before}, {"x": after})) for before, after in cases]"#,
        row,
    );
    assert_eq!(result, json!([false, true, true, true, true, true, true]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn guards_reject_size_and_work_regressions_but_ignore_elapsed_time() {
    let row = json!({"counter_running_percent": [100.0], "median_instructions": 100,
        "total_counter_running_percent": [100.0], "median_total_instructions": 150, "output_bytes": 50});
    let result = evaluate(
        r#"from wasm_measure import regressions
old = data
variants = [old, None, dict(old, median_total_instructions=155), dict(old, output_bytes=51),
            dict(old, counter_running_percent=[98.0]), dict(old, elapsed_seconds=[9999]),
            dict(old, counter_running_percent=[]), dict(old, counter_running_percent=[float("nan")])]
result = [bool(regressions({"x": old}, {"x": row} if row is not None else {})) for row in variants]"#,
        row,
    );
    assert_eq!(result, json!([false, true, true, true, true, false, true, true]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn direct_measurement_balances_orders_and_cleans_previous_outputs() {
    let temporary = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"from pathlib import Path
from unittest.mock import patch
import wasm_measure as bench
output = Path(data)
seen, stale = [], []
def direct(command, **kwargs):
    stale.append(output.exists())
    if command[0] in ("perf", "/usr/bin/time"):
        counters = Path(command[command.index("-o") + 1])
        counters.write_text("100,,instructions:u,1,100\n150,,instructions,1,100\n" if command[0] == "perf" else "20 0.01 0.02\n")
    else:
        seen.append(command[0])
    output.write_bytes(b"constant")
    return 2.0, 0, True, ""
with patch.object(bench.bench_exec, "run", side_effect=direct):
    rows = bench.measure({arm: [arm] for arm in ("A", "B", "C")}, output, 6, {},
                         rss_samples=6, order_key="fixture")
    calls, stale_outputs = seen.copy(), stale.copy()
    one = bench.measure({"bald": ["bald"]}, output, 2, {})
result = {"rows": rows, "calls": calls, "stale": stale_outputs, "one": one}"#,
        json!(temporary.path().join("out.wasm")),
    );
    let rows = result["rows"].as_object().unwrap();
    assert_eq!(rows.len(), 3);
    let orders: Vec<Vec<String>> =
        serde_json::from_value(rows["A"]["sample_orders"]["elapsed_seconds"].clone()).unwrap();
    assert_eq!(orders.len(), 6);
    for (arm, row) in rows {
        for position in 0..3 {
            assert_eq!(orders.iter().filter(|order| &order[position] == arm).count(), 2);
        }
        assert_eq!(row["median_elapsed_seconds"], 0.002);
        assert!((row["median_cpu_seconds"].as_f64().unwrap() - 0.03).abs() < 5e-8);
        assert_eq!(row["median_instructions"].as_f64(), Some(100.0));
        assert_eq!(row["median_total_instructions"].as_f64(), Some(150.0));
        assert_eq!(row["total_counter_running_percent"], json!(vec![100.0; 6]));
    }
    assert_eq!(result["calls"], json!(orders.into_iter().flatten().collect::<Vec<_>>()));
    let stale = result["stale"].as_array().unwrap();
    assert!(!stale.is_empty() && stale.iter().all(|flag| *flag == Value::Bool(false)));
    assert_eq!(result["one"]["bald"]["sample_orders"]["elapsed_seconds"], json!([["bald"], ["bald"]]));
    assert_eq!(result["one"]["bald"]["median_elapsed_seconds"], 0.002);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn successful_exit_with_undrained_descendants_fails_measurement() {
    let temporary = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"from pathlib import Path
from unittest.mock import patch
import wasm_measure as bench
with patch.object(bench.bench_exec, "run", return_value=(1, 0, False, "orphan")):
    try:
        bench.measure({"A":["A"], "B":["B"]}, Path(data), 2, {})
    except RuntimeError as e:
        result = str(e)
    else:
        result = None"#,
        json!(temporary.path().join("out.wasm")),
    );
    assert!(result.as_str().unwrap().contains("did not drain"), "{result}");
}
