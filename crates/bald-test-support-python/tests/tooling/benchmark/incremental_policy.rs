use serde_json::json;

use super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn requires_strict_ratios_and_new_coverage_for_cold_review() {
    let result = evaluate(
        r#"from incremental_perf_policy import MODES, assess
def decision(mode, ratio, **extra):
    return assess(dict(mode=mode, ratio=ratio, **extra))["policy_decision"]
result = {
    "modes": {mode: [decision(mode, 1.02, coverage="new R64 patch"),
                     *[decision(mode, r) for r in data]] for mode in MODES},
    "blank": [decision("cold-cache", 1.02, coverage=c) for c in ("", "  ")],
}"#,
        json!([0.5, 1.0, 1.015, 1.015001]),
    );
    let modes = result["modes"].as_object().unwrap();
    assert!(modes.contains_key("cold-cache") && modes.len() > 1);
    for (mode, result) in modes {
        let reviewed = if mode == "cold-cache" { "review_cold_setup_cost" } else { "hold_regression" };
        assert_eq!(*result, json!([reviewed, "pass", "pass", "pass", "hold_regression"]), "{mode}");
    }
    assert_eq!(result["blank"], json!(["hold_regression", "hold_regression"]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn rejects_invalid_measurements_and_empty_reviews() {
    let result = evaluate(
        r#"from incremental_perf_policy import assess, review
def error(fn, row):
    try:
        fn(row)
    except ValueError as e:
        return type(e).__name__
result = [error(assess, dict(mode="cold-cache", ratio=ratio, coverage="new case"))
          for ratio in [*data, float("nan"), float("inf"), float("-inf")]]
result += [error(assess, {"mode": "unknown", "ratio": 1}),
           error(assess, {"mode": "cold-cache", "ratio": 1, "coverage": True}),
           error(review, {"rows": []})]"#,
        json!([0, -1, true, "1.01", null]),
    );
    assert_eq!(result, json!(vec!["ValueError"; 11]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn preserves_raw_evidence_and_does_not_hide_warm_regressions() {
    let row = json!({"mode": "cold-cache", "ratio": 1.025, "coverage": "new R64 patch",
        "milliseconds": 4.1, "baseline_milliseconds": 4.0, "evidence": "raw.json", "decision": "old_cold_hold"});
    let result = evaluate(
        r#"from incremental_perf_policy import review
row, cold, warm = data
report = review(dict(rows=[row], source="commit", decision="old_report_hold"))
result = {"row": row, "report": report, "cold_and_warm": review(dict(rows=[cold, warm])),
          "cold": review(dict(rows=[cold]))}"#,
        json!([row, {"mode": "cold-cache", "ratio": 1.03, "coverage": "new patch"}, {"mode": "edited", "ratio": 1.02}]),
    );
    assert_eq!(result["row"], row);
    let report = &result["report"];
    for (key, expected) in row.as_object().unwrap() {
        assert_eq!(report["rows"][0][key], *expected, "{key}");
    }
    for (report, decision) in [
        (report, "review_cold_setup_cost"),
        (&result["cold_and_warm"], "hold_regression"),
        (&result["cold"], "review_cold_setup_cost"),
    ] {
        assert_eq!(report["policy_decision"], decision);
    }
    assert_eq!(report["decision"], "old_report_hold");
}
