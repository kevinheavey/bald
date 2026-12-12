use crate::support::{self, WalkOptions};

#[test]
fn gnu_provide_hidden_runs_with_other_selected_providers() {
    let mut script = bald_script_parse::parse_linking_for(
        "HIDDEN(b = 2); PROVIDE(c = 3); PROVIDE_HIDDEN(d = 4);",
        None,
        false,
        false,
    )
    .unwrap()
    .sections
    .unwrap();
    script.default_precedes = true;
    let provided = script.effective_assignments().filter(|a| a.provide).map(|a| a.id).collect();
    let pass = support::walk(
        &mut [],
        &script,
        &[],
        &[],
        WalkOptions { provided_symbols: Some(&provided), ..WalkOptions::default() },
    );
    assert_eq!(pass.symbols[b"b".as_slice()], 2);
    assert_eq!(pass.symbols[b"c".as_slice()], 3);
    assert_eq!(pass.symbols[b"d".as_slice()], 4);
}
