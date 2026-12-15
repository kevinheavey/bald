#![cfg(kani)]

use bald_args_diagnostics::Diagnostics;
use bald_args_state::ParseState;
use std::mem::ManuallyDrop;

fn choice() -> (&'static str, Option<usize>, bool) {
    match kani::any::<u8>() % 7 {
        0 => ("/eRrOrLiMiT:bad", None, true),
        1 => ("-errorlimit:X", None, false),
        2 => ("/?ERRORLIMIT:-1", Some(usize::MAX), true),
        3 => ("-?errorlimit:0", Some(0), true),
        4 => ("-errorlimit:1", Some(1), false),
        5 => ("/errorlimit:2", Some(2), true),
        _ => ("file.obj", None, false),
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn only_owned_error_limits_replace_the_winning_value_and_error() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let diagnostics = ManuallyDrop::new(Diagnostics::default());
    let named = kani::any();
    let mut selected: bool = kani::any();
    state.pe.lld_link = selected;
    let mut expected_limit: usize = kani::any();
    state.diagnostics.args.error_limit = expected_limit;
    let mut invalid = None;
    for _ in 0..2 {
        let (word, value, selects_coff) = choice();
        let owned = word != "file.obj" && (named || selected || selects_coff);
        let had_error = invalid.is_some();
        assert_eq!(bald_args_coff_error_limit::handle(word, named, &mut state, &diagnostics), owned);
        if owned {
            invalid = if value.is_none() { Some(word) } else { None };
            expected_limit = value.unwrap_or(20);
            selected |= selects_coff;
        }
        assert_eq!(state.pe.lld_link, selected);
        assert_eq!(state.diagnostics.args.error_limit, expected_limit);
        assert_eq!(
            state.coff_limit_error.as_ref().map(|operand| operand.parts()),
            invalid.and_then(|word| word.split_once(':'))
        );
        kani::cover!(owned && had_error && value == Some(0));
        kani::cover!(!owned && !named && !selected && word.starts_with('-'));
    }
}
