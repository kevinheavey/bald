use bald_layout_script_replay::rounds::most;

fn rounds(body: &str) -> usize {
    let script = bald_script_parse::parse(&format!("SECTIONS {{ {body} }}")).unwrap().sections.unwrap();
    most(&script, &[])
}

#[test]
fn only_what_waits_for_a_value_adds_rounds() {
    let many = |assignment: fn(usize) -> String| (0..5_000).map(assignment).collect::<String>();
    // A short script keeps a round for each statement.
    assert_eq!(rounds("a = b; b = c; c = .;"), 32 + 2 * 3);
    let pair = "x = SIZEOF(.b); . = . + x; .b : { *(.b) }";
    assert_eq!(rounds(&(many(|at| format!("a{at} = .;")) + pair)), 256 + 2 * 2);
    assert_eq!(rounds(&(many(|at| format!("a{at} = ALIGN(8) + 4;")) + pair)), 256 + 2 * 2);
    // A chain keeps two rounds for each of its links.
    assert!(rounds(&many(|at| format!("a{at} = a{} + 4;", at + 1))) >= 10_000);
    // A comparison may stop a growth after any number of rounds.
    let stops = "x = SIZEOF(.b) < 900 ? 1 : 0; .b : { . = . + x; }";
    assert_eq!(rounds(&(many(|at| format!("a{at} = .;")) + stops)), 32 + 2 * 5_002);
}
