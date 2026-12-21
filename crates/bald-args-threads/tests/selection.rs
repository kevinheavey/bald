use bald_args_threads::{Grammar, Request, Threads};

#[test]
fn a_failed_setting_keeps_both_the_count_and_its_original_spelling() {
    let mut state = Threads::default();
    let grammar = Grammar::select(true, true);
    state.apply::<16>(Request::Count("0x10"), grammar).unwrap();
    for invalid in ["", "+1", "0", "0178", "0b20", "17", "18446744073709551616", "２"] {
        assert_eq!(state.apply::<16>(Request::Count(invalid), grammar), Err(invalid));
        assert_eq!(state.workers(), Some(16));
        assert_eq!(state.thinlto_error(|| false), Some("0x10"));
        assert_eq!(state.thinlto_error(|| true), None);
    }
    for (request, count) in [(Request::Count("010"), Some(8)), (Request::Single, Some(1)), (Request::Automatic, None)] {
        state.apply::<16>(request, grammar).unwrap();
        assert_eq!(state.workers(), count);
        assert_eq!(state.thinlto_error(|| panic!("unexpected ThinLTO lookup")), None);
    }
}
