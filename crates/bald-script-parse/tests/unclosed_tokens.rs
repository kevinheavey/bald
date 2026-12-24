//! Scripts that are wrong in a great many places, where reading to an end of
//! the file from each of them takes minutes.
use bald_script_parse::parse_linking_for;

#[test]
fn unclosed_brackets_are_looked_for_once() {
    let script = parse_linking_for(&format!("INPUT({})", "[a ".repeat(300_000)), None, false, true);
    assert_eq!(script.unwrap().inputs.len(), 300_000);
    // Classes in front of an unclosed bracket still hold their names together.
    let script = parse_linking_for("INPUT([ab ]x [a b[c ]d [e f)", None, false, true).unwrap();
    assert_eq!(script.inputs.len(), 4);
}

#[test]
fn stray_punctuation_does_not_count_lines_each_time() {
    for lld in [false, true] {
        for source in ["SECTIONS { .t : { @ } }", "SECTIONS { @ }"] {
            // Only how long it takes is of interest.
            let _ = parse_linking_for(&source.replace('@', &"{\n".repeat(300_000)), None, false, lld);
        }
    }
}
