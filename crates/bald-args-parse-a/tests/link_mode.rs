#![cfg(kani)]

use bald_args_common::InputKind;
use bald_args_parse_a::{State, link_mode::apply};
use bald_args_state::ParseState;

fn dispatch(s: &mut ParseState<'_>, flag: &str) -> Result<bool, &'static str> {
    apply(
        &mut State {
            input: &mut s.input,
            formats: &mut s.script.input_format_events,
            common: &mut s.common,
            elf_layout: &mut s.elf_layout,
            elf_link: &mut s.elf_link,
            elf_dynamic: &mut s.elf_dynamic,
            diagnostics: &mut s.diagnostics,
            macho: &mut s.macho,
            pe_gnu: false,
        },
        flag,
    )
}

#[derive(Clone, Copy, PartialEq, kani::Arbitrary)]
enum Switch {
    Partial,
    Executable,
    Dynamic,
    Static,
}

impl Switch {
    fn apply(self, s: &mut ParseState<'_>) {
        let result = match self {
            Self::Partial => dispatch(s, "-r"),
            Self::Executable => dispatch(s, "-no-pie"),
            Self::Dynamic => dispatch(s, "-Bdynamic"),
            Self::Static => dispatch(s, "-Bstatic"),
        };
        assert!(result == Ok(true));
    }
}

#[kani::proof]
#[kani::unwind(32)]
fn gnu_library_search_after_mode_sequence() {
    let mut s = ParseState::default();
    let (first, second): (Switch, Switch) = kani::any();
    let mut partial = false;
    let mut archive = false;
    // GNU ld 2.44 lexsup.c: -r selects both partial output and static search.
    // -no-pie only replaces the output kind. ldfile.c forces archives for final -r.
    for flag in [first, second] {
        flag.apply(&mut s);
        match flag {
            Switch::Partial => {
                partial = true;
                archive = true;
            }
            Switch::Executable => partial = false,
            Switch::Dynamic => archive = false,
            Switch::Static => archive = true,
        }
    }
    let library = s.input.input(InputKind::Lib(String::new()), true);
    assert!((s.common.relocatable || library.link_static) == (partial || archive));
}
