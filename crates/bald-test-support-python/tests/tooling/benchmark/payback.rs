use serde_json::json;

use super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn payback_sequences_keep_learning_edits_and_all_evaluation_steps() {
    let counts = [2, 4, 8, 16];
    let cases = [
        (2, "burst"),
        (4, "burst"),
        (8, "burst"),
        (16, "burst"),
        (8, "broad"),
        (8, "phase-shift"),
        (4, "unchanged"),
        (16, "unchanged"),
    ];
    let result = evaluate(
        r#"sequence = load_script("bench-relink-payback.py").edit_sequence
result = [sequence(count, kind) for count, kind in data]"#,
        json!(cases),
    );
    let steps: Vec<Vec<(String, String)>> = serde_json::from_value(result).unwrap();
    assert_eq!(steps.len(), cases.len());
    for (count, burst) in counts.into_iter().zip(&steps[..4]) {
        assert_eq!(burst.len(), count + 4);
        assert_eq!(burst.iter().filter(|(phase, _)| phase == "training").count(), count);
        let variants: Vec<_> = burst.iter().map(|(_, variant)| variant.as_str()).collect();
        assert_eq!(&variants[..count], ["resize", "base"].repeat(count / 2));
        assert_eq!(&variants[count..], ["null", "null", "local", "null"]);
    }
    assert_eq!(steps[4].len(), 20);
    let shifted: Vec<_> = steps[5][8..].iter().map(|(_, variant)| variant.as_str()).collect();
    assert_eq!(shifted, ["resize", "null", "base", "null", "local", "null", "null", "null"]);
    for (count, burst, unchanged) in [(4, &steps[1], &steps[6]), (16, &steps[3], &steps[7])] {
        assert_eq!(unchanged.len(), count + 4);
        assert_eq!(unchanged[..count], burst[..count]);
        assert!(unchanged[count..].iter().all(|(phase, variant)| phase == "evaluation" && variant == "null"));
    }
}
