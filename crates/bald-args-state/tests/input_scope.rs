//! The option words that change how later operands are taken. The stack of
//! saved states is proved in verification/aeneas/CliInputsRefines.lean.
use bald_args_state::InputState;
use bald_args_state::scope::ScopeOption;

fn apply(input: &mut InputState<'_>, stack: &mut Vec<bald_args_state::SavedInputState>, word: &str) -> bool {
    input.change_scope(stack, ScopeOption::parse(word).unwrap()).is_ok()
}

fn flags(input: &InputState<'_>) -> [bool; 4] {
    [input.as_needed, input.copy_needed, input.whole_archive, input.link_static]
}

#[test]
fn each_word_changes_its_own_state_and_a_saved_state_comes_back() {
    for bits in 0..16 {
        let prior: [bool; 4] = std::array::from_fn(|at| bits >> at & 1 == 1);
        for (word, at, on) in [
            ("--as-needed", 0, true),
            ("--no-as-needed", 0, false),
            ("--whole-archive", 2, true),
            ("--no-whole-archive", 2, false),
        ] {
            let (mut input, mut stack) = (InputState::default(), Vec::new());
            [input.as_needed, input.copy_needed, input.whole_archive, input.link_static] = prior;
            assert!(!apply(&mut input, &mut stack, "--pop-state"));
            assert!(apply(&mut input, &mut stack, "--push-state"));
            assert_eq!((flags(&input), stack.len()), (prior, 1));
            assert!(apply(&mut input, &mut stack, word));
            let mut changed = prior;
            changed[at] = on;
            assert_eq!((flags(&input), stack.len()), (changed, 1));
            assert!(apply(&mut input, &mut stack, "--pop-state"));
            assert_eq!((flags(&input), stack.len()), (prior, 0));
        }
    }
}
