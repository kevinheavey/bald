//! The proofs cover the decision. These check that each part of it reaches its place in the parser's state.
use bald_args_plain::link_mode::{Route, apply, route};
use bald_args_state::ParseState;

fn run(state: &mut ParseState<'_>, flag: &str) {
    let ld64 = state.macho.ld64_syntax;
    let Some(Route::Switch(mode, result)) =
        route(&mut state.common.mode, flag, &mut std::iter::empty(), false, ld64, false)
    else {
        panic!("{flag} is no switch");
    };
    apply(
        false,
        &mut state.input,
        &mut state.common,
        &mut state.elf_layout,
        &mut state.elf_link,
        &mut state.macho,
        mode,
        result,
    )
    .unwrap();
}

fn settings(state: &ParseState<'_>) -> [bool; 7] {
    [
        state.elf_layout.static_mode,
        state.input.link_static,
        state.macho.static_executable,
        state.macho.bundle,
        state.macho.no_pie,
        state.macho.pie,
        state.elf_link.args.relocatable_constructors,
    ]
}

#[test]
fn each_setting_is_read_from_and_written_to_its_own_place() {
    for set in 0..7 {
        let mut state = ParseState::default();
        let places = [
            &mut state.elf_layout.static_mode,
            &mut state.input.link_static,
            &mut state.macho.static_executable,
            &mut state.macho.bundle,
            &mut state.macho.no_pie,
            &mut state.macho.pie,
            &mut state.elf_link.args.relocatable_constructors,
        ];
        for (i, place) in places.into_iter().enumerate() {
            *place = i == set;
        }
        // The kind of an executable changes none of them.
        run(&mut state, "-no-pie");
        assert_eq!(settings(&state), std::array::from_fn(|i| i == set));
    }
}

#[test]
fn switches_write_their_settings() {
    let mut state = ParseState::default();
    run(&mut state, "-static");
    assert_eq!(settings(&state), [true, true, true, false, false, false, false]);
    run(&mut state, "-Bdynamic");
    assert_eq!(settings(&state), [true, false, true, false, false, false, false]);

    let mut state = ParseState::default();
    run(&mut state, "-Ur");
    assert_eq!(settings(&state), [false, true, false, false, false, false, true]);
    assert!(state.common.mode.relocatable());

    let mut state = ParseState::default();
    (state.macho.ld64_syntax, state.macho.bundle, state.macho.no_pie) = (true, true, true);
    run(&mut state, "-pie");
    assert_eq!(settings(&state), [false, false, false, true, false, true, false]);
}
