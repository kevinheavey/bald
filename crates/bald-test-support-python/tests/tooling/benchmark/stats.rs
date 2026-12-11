use std::collections::BTreeMap;
use std::time::Duration;

use serde_json::json;

use super::super::{evaluate, evaluate_with_timeout, python};

#[test]
#[ignore = "requires the validation Python toolchain"]
fn complete_frames_balance_positions_precedence_and_carryover() {
    let result = evaluate(
        r#"import bench_stats, hashlib
def orders(n, key):
    return bench_stats.balanced_arm_orders(tuple(map(str, range(n))), 2*n, key)
legacy = [bench_stats.balanced_arm_orders(("bald", "wild", "mold"), i, "canonical-unchanged")
          for i in range(1, 25)]
result = {"frames": [orders(n, key) for n in range(2, 13) for key in data],
          "legacy_digest": hashlib.sha256(json.dumps(legacy).encode()).hexdigest()}"#,
        json!(["copy-1", "copy-2"]),
    );
    assert_eq!(result["legacy_digest"], "e4bb5a24f9badcc768d9454a7fdbf9e1e8e3f499af95820b1aa990128d1c0afe");
    let frames: Vec<Vec<Vec<String>>> = serde_json::from_value(result["frames"].clone()).unwrap();
    assert_eq!(frames.len(), 22);
    for (frame, rows) in frames.into_iter().enumerate() {
        let n = 2 + frame / 2;
        assert_eq!(rows.len(), 2 * n);
        let rows: Vec<Vec<usize>> =
            rows.iter().map(|row| row.iter().map(|arm| arm.parse().unwrap()).collect()).collect();
        let mut adjacent = BTreeMap::new();
        for row in &rows {
            assert_eq!(row.len(), n);
            for pair in row.windows(2) {
                *adjacent.entry((pair[0], pair[1])).or_insert(0) += 1;
            }
        }
        assert_eq!(adjacent.len(), n * (n - 1));
        assert!(adjacent.values().all(|&count| count == 2));
        for arm in 0..n {
            for position in 0..n {
                assert_eq!(rows.iter().filter(|row| row[position] == arm).count(), 2);
            }
            for other in (0..n).filter(|&other| other != arm) {
                assert_eq!(
                    rows.iter()
                        .filter(|row| {
                            row.iter().position(|&value| value == arm).unwrap()
                                < row.iter().position(|&value| value == other).unwrap()
                        })
                        .count(),
                    n
                );
            }
        }
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn textbook_quantiles_ratios_verdicts_and_holm_correction() {
    let quantiles = [
        (0.975, 1, 12.706),
        (0.975, 3, 3.182),
        (0.995, 7, 3.499),
        (0.9975, 3, 7.453),
        (0.975, 11, 2.201),
        (0.975, 30, 2.042),
    ];
    let result = evaluate(
        r#"import bench_stats as stats
quantiles, fast, slow = data
ratio, reverse = stats.paired_ratio(fast, slow), stats.paired_ratio(slow, fast)
result = {
    "quantiles": [stats.t_quantile(p, df) for p, df, _ in quantiles],
    "exact": stats.paired_ratio([10.0, 20.0], [20.0, 40.0]),
    "ratio": ratio, "reverse": reverse,
    "verdicts": [stats.verdict(x) for x in (ratio, reverse, (1.002, 0.995, 1.008), (1.02, 1.005, 1.04))],
    "p": stats.one_sided_p(fast, slow),
    "holm": [stats.holm([0.001, 0.04, 0.03, 0.2]), stats.holm([0.001, 0.01, 0.02])],
}"#,
        json!([quantiles, [100.0, 101.0, 99.0, 100.5], [130.0, 131.0, 129.5, 130.2]]),
    );
    let actual: [f64; 6] = serde_json::from_value(result["quantiles"].clone()).unwrap();
    for ((probability, df, expected), actual) in quantiles.into_iter().zip(actual) {
        assert!((actual - expected).abs() <= 5e-4, "{probability}, df={df}: {actual} vs {expected}");
    }
    assert_eq!(result["exact"], json!([2.0, 2.0, 2.0]));
    let ratio: [f64; 3] = serde_json::from_value(result["ratio"].clone()).unwrap();
    let reverse: [f64; 3] = serde_json::from_value(result["reverse"].clone()).unwrap();
    assert!((ratio[0] * reverse[0] - 1.0).abs() <= 1e-9);
    assert!((ratio[1] * reverse[2] - 1.0).abs() <= 1e-9);
    assert_eq!(result["verdicts"], json!(["win", "loss", "parity", "inconclusive"]));
    assert!(result["p"]["win"].as_f64().unwrap() < 1e-5 && result["p"]["loss"].as_f64().unwrap() > 0.99);
    assert_eq!(result["holm"], json!([[true, false, false, false], [true, true, true]]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn noisy_paired_samples_keep_nominal_coverage() {
    let rounds = [4, 8, 12];
    let result = evaluate_with_timeout(
        &mut python(),
        r#"import bench_stats as stats
import math, random
rng = random.Random(1)
def intervals(rounds, trials):
    for _ in range(trials):
        a = [100.0 * math.exp(rng.gauss(0, 0.03)) for _ in range(rounds)]
        b = [x * 1.2 * math.exp(rng.gauss(0, 0.02)) for x in a]
        yield stats.paired_ratio(a, b)[1:]
result = [list(intervals(rounds, data[1])) for rounds in data[0]]"#,
        json!([rounds, 4000]),
        Duration::from_secs(120),
    );
    let sets: [Vec<[f64; 2]>; 3] = serde_json::from_value(result).unwrap();
    for (rounds, intervals) in rounds.into_iter().zip(sets) {
        assert_eq!(intervals.len(), 4000);
        let hits = intervals.iter().filter(|[low, high]| *low <= 1.2 && 1.2 <= *high).count();
        let coverage = hits as f64 / intervals.len() as f64;
        assert!((0.93..=0.97).contains(&coverage), "{rounds} rounds: {coverage}");
    }
}
