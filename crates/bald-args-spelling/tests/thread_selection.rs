#![cfg(kani)]

use bald_args_spelling::threads::{Grammar, Threads};

#[kani::proof]
#[kani::unwind(16)]
fn thread_selection_and_thinlto_override() {
    let lld: bool = kani::any();
    let decimal = !lld && kani::any();
    let grammar = if lld {
        Grammar::ElfLld
    } else if decimal {
        Grammar::Decimal
    } else {
        Grammar::BaseZero
    };
    let limit: usize = kani::any();
    let spelling = kani::any_where(|i: &u8| *i < 6);
    let explicit: bool = kani::any();
    match spelling {
        0 => check("2", grammar, limit, Some(2), false, explicit),
        1 => check("0x2", grammar, limit, (!decimal).then_some(2), lld, explicit),
        2 => check("010", grammar, limit, Some(if decimal { 10 } else { 8 }), false, explicit),
        3 => check("0", grammar, limit, None, false, explicit),
        4 => check("x", grammar, limit, None, false, explicit),
        _ => check("0b11", grammar, limit, (!decimal).then_some(3), lld, explicit),
    }
    let workers: usize = kani::any();
    assert_eq!(Threads::count(workers).workers(), Some(workers));
    assert!(Threads::count(workers).thinlto_error(|| panic!("unexpected fallback")).is_none());
    assert_eq!(Threads::default().workers(), None);
}

fn check(word: &str, grammar: Grammar, limit: usize, expected: Option<usize>, fallback_invalid: bool, explicit: bool) {
    let selected = Threads::parse(word, grammar, limit);
    let expected = expected.filter(|&count| count <= limit);
    assert_eq!(selected.is_some(), expected.is_some());
    if let Some(selected) = selected {
        assert_eq!(selected.workers(), expected);
        let mut queried_jobs = false;
        let error = selected.thinlto_error(|| {
            queried_jobs = true;
            explicit
        });
        assert_eq!(queried_jobs, fallback_invalid);
        assert_eq!(error.is_some(), fallback_invalid && !explicit);
        if let Some(operand) = error {
            assert_eq!(operand.len(), word.len());
            for (actual, expected) in operand.bytes().zip(word.bytes()) {
                assert_eq!(actual, expected);
            }
        }
        kani::cover!(fallback_invalid && explicit && error.is_none(), "explicit ThinLTO jobs override the spelling");
    }
}
