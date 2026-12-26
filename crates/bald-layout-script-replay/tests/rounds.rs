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

#[test]
fn a_circle_of_growing_symbols_ends_at_once() {
    let circle = |size: usize, step: &str| -> String {
        (0..size).map(|at| format!("x{at} = x{}{step};", (at + 1) % size)).collect()
    };
    let refused = |body: &str| rounds(body) == 0;
    assert!(refused(&circle(2, " + 1")));
    assert!(refused(&circle(5_000, " + 1")));
    assert!(refused(&(circle(300, "") + "a = 4 + b; b = a;")));
    // More sums can read it, and other statements can stand beside it.
    assert!(refused(&(circle(3, " + 1") + "y = x1 + 4; z = y; . = . + 4; .b : { *(.b) end = .; }")));
    // These can settle.
    assert!(!refused(&circle(3, "")));
    assert!(!refused(&circle(3, " + 0")));
    assert!(!refused("a = b + 1; b = c + 1; c = .;"));
    assert!(!refused("x0 = x1 + 1; x1 = x0 + 1; x1 = 4;"));
    assert!(!refused("x0 = x1 + 1; PROVIDE(x1 = x0 + 1);"));
    assert!(!refused("x0 = x1 + 1; x1 = MIN(x0 + 1, 900);"));
    assert!(!refused("x0 = x0 + 1;"));
    assert!(!refused("x0 = x1 + 1; .b : { x1 = x0 + 1; }"));
    // These could fail in another way first.
    for read in [". = x0;", "y = 4 / (x0 - 90);", "ASSERT(x0 < 90, \"\")", "y = x0 + 4; .b y : { *(.b) }"] {
        assert!(!refused(&(circle(3, " + 1") + read)), "{read}");
    }
}
