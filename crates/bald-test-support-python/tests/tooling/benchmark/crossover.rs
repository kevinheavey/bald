use std::collections::BTreeMap;
use std::fs;

use serde_json::{Value, json};

use super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn records_host_resources_and_marks_missing_or_malformed_values_unknown() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let stat = root.join("stat");
    let cgroup = root.join("cpu.stat");
    let missing = root.join("missing");
    let malformed = root.join("malformed");
    fs::write(&stat, "cpu 100 0 10 500 0 0 0 30\ncpu2 10 0 2 50 0 0 1 25 0 0\ncpu3 20 0 4 60 0 0 0 5 0 0\n").unwrap();
    fs::write(&cgroup, "usage_usec 1234\nnr_throttled 5\nthrottled_usec 600\n").unwrap();
    fs::write(&malformed, "cpu2 invalid\n").unwrap();
    let result = evaluate(
        r#"from pathlib import Path
probe = load_script("bench-relink-vs-cold.py").host_resources
result = [probe(Path(root), [2], proc_stat=Path(stat), cgroup_cpu=Path(cgroup))
          for root, stat, cgroup in data]"#,
        json!([[root, &stat, &cgroup], [&missing, &missing, &missing], [&missing, &malformed, &malformed]]),
    );
    let cpu = result[0]["cpu_ticks"].as_object().unwrap();
    assert_eq!(cpu.len(), 1);
    assert_eq!(cpu["cpu2"]["steal"], 25);
    assert_eq!(result[0]["cgroup_cpu_stat"]["throttled_usec"], 600);
    assert!(result[0]["disk"]["total_bytes"].as_u64().unwrap() > 0);
    for unknown in &result.as_array().unwrap()[1..] {
        assert!(unknown["cpu_ticks"].is_null() && unknown["cgroup_cpu_stat"].is_null() && unknown["disk"].is_null());
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn complete_crossover_blocks_balance_positions_and_predecessors() {
    let counts = [2, 3, 4, 6];
    let cases = counts.map(|count| (count, if count % 2 == 0 { count } else { 2 * count }));
    let result = evaluate(
        r#"import random
orders = load_script("bench-relink-vs-cold.py").round_orders
result = [orders(list(range(count)), rounds, random.Random(1749)) for count, rounds in data]"#,
        json!(cases),
    );
    let schedules: [Vec<Vec<usize>>; 4] = serde_json::from_value(result).unwrap();
    for ((count, rounds), orders) in cases.into_iter().zip(schedules) {
        let mut positions = BTreeMap::new();
        let mut predecessors = BTreeMap::new();
        for order in orders {
            for (position, &role) in order.iter().enumerate() {
                *positions.entry((position, role)).or_insert(0) += 1;
            }
            for pair in order.windows(2) {
                *predecessors.entry((pair[0], pair[1])).or_insert(0) += 1;
            }
        }
        let expected = rounds / count;
        assert_eq!(positions.len(), count * count);
        assert!(positions.values().all(|&value| value == expected));
        assert_eq!(predecessors.len(), count * (count - 1));
        assert!(predecessors.values().all(|&value| value == expected));
    }
}

fn rows(case: &str, binary: &str, data: &[(&str, u32, u32)]) -> Vec<Value> {
    (0..16)
        .flat_map(|pair| {
            data.iter().map(move |(mode, wall, cpu)| {
            json!({"case": case, "binary": binary, "pair": pair, "mode": mode, "wall_ms": wall, "cpu_ms": cpu})
        })
        })
        .collect()
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn crossover_judges_each_binary_metric_and_cold_reference_on_its_own() {
    let slow = [("cold", 10, 10), ("incremental", 12, 12)];
    let parity_with_baseline: Vec<_> =
        rows("edit", "baseline", &slow).into_iter().chain(rows("edit", "candidate", &slow)).collect();
    let split: Vec<_> = rows("edit", "baseline", &[("cold", 10, 10), ("incremental", 12, 15)])
        .into_iter()
        .chain(rows("edit", "candidate", &[("cold", 10, 10), ("incremental", 5, 15)]))
        .collect();
    let references = rows("edit", "candidate", &[("cold", 10, 10), ("cold-cache", 15, 15), ("incremental", 12, 12)]);
    let parity = rows("null", "candidate", &[("cold", 1, 1), ("incremental", 1, 1)]);
    let result = evaluate(
        r#"summarize = load_script("bench-relink-vs-cold.py").summarize
result = [summarize(rows) for rows in data]"#,
        json!([parity_with_baseline, split, references, parity]),
    );
    let cases: [Vec<Value>; 4] = serde_json::from_value(result).unwrap();
    assert_eq!(cases[0].len(), 4);
    for row in &cases[0] {
        assert_eq!(row["verdict"], "slower");
        assert_eq!(row["confidence_95"], json!([1.2, 1.2]));
    }
    for (rows, dimension, key, metric, expected) in [
        (&cases[1], "binary", "candidate", "wall_ms", "faster"),
        (&cases[1], "binary", "baseline", "wall_ms", "slower"),
        (&cases[1], "binary", "candidate", "cpu_ms", "slower"),
        (&cases[2], "reference", "cold", "wall_ms", "slower"),
        (&cases[2], "reference", "cold-cache", "wall_ms", "faster"),
    ] {
        let row = rows
            .iter()
            .find(|row| row[dimension] == key && row["metric"] == metric)
            .unwrap_or_else(|| panic!("missing case {dimension}={key}, {metric}: {rows:?}"));
        assert_eq!(row["verdict"], expected, "{row}");
    }
    assert_eq!(cases[3].len(), 2);
    assert!(cases[3].iter().all(|row| row["verdict"] == "inconclusive"));
}
