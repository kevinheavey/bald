use serde_json::{Value, json};

use super::evaluate;

fn row(win: f64, loss: f64, rounds: u32, verdict: &str) -> Value {
    json!({"rounds": rounds, "comparisons": {"wild": {"p": {"win": win, "loss": loss}, "verdict": verdict}}})
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn family_claims_account_for_early_looks_and_both_directions() {
    let cases = [
        vec![row(1e-8, 1.0, 4, "win"), row(0.005, 1.0, 4, "win")],
        vec![row(0.0015, 1.0, 4, "win"), row(0.0015, 1.0, 4, "win")],
        vec![row(0.0, 1.0, 16, "inconclusive")],
        vec![row(1e-8, 1.0, 4, "win"), row(1.0, 1e-8, 16, "loss")],
        vec![row(1e-8, 1.0, 12, "win")],
    ];
    let results = evaluate(
        r#"scorecard = load_script("test-bench-scorecard.py").load_scorecard()
def verdict(rows):
    for row in rows:
        row["max_rounds"] = scorecard.HEADLINE_ROUNDS
    try:
        return [scorecard.headline_family_verdicts(rows), rows]
    except ValueError as e:
        return type(e).__name__
result = [verdict(rows) for rows in data]"#,
        json!(cases),
    );
    assert_eq!(results[0][0]["wins"], 1);
    let p = results[0][1][1]["comparisons"]["wild"]["family_p"]["win"].as_f64().unwrap();
    assert!((p - 0.05).abs() < 5e-8, "{p}");
    assert_eq!(results[1][0]["wins"], 0);
    assert_eq!(results[1][0]["losses"], 0);
    assert_eq!(results[2][0]["wins"], 0);
    assert_eq!(results[2][1][0]["comparisons"]["wild"]["family_verdict"], "not established");
    assert_eq!(results[3][0]["wins"], 1);
    assert_eq!(results[3][0]["losses"], 1);
    assert_eq!(results[4], "ValueError");
}
