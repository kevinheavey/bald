#![cfg(not(kani))]

use bald_args_diagnostics::Diagnostics;
use bald_args_parse_b::{State, handle};
use bald_args_state::{ParseAction, ParseState, ZOptions};
use bald_args_values::handle_z_with_warning;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Stack {
    permission: Option<bool>,
    omit: bool,
    conditional: bool,
    size: Option<u64>,
}

impl Stack {
    fn read(z: &ZOptions) -> Self {
        Self {
            permission: z.execstack,
            omit: z.flags.nognustack,
            conditional: z.flags.execstack_if_needed,
            size: z.flags.stack_size,
        }
    }

    fn apply(self, z: &mut ZOptions) {
        z.execstack = self.permission;
        z.flags.nognustack = self.omit;
        z.flags.execstack_if_needed = self.conditional;
        z.flags.stack_size = self.size;
    }
}

fn check_dispatch(lld: bool, joined: bool, keyword: &str, initial: Stack) {
    let mut state = ParseState::default();
    state.set_lld(lld, Vec::new());
    assert_eq!(
        Stack::read(&state.elf_link.z),
        Stack { permission: lld.then_some(false), omit: false, conditional: false, size: None }
    );
    initial.apply(&mut state.elf_link.z);
    state.elf_link.ignored_z.push("earlier".into());
    let diagnostics = Diagnostics::default();
    diagnostics.set_lld(lld);
    diagnostics.retain_warnings();

    let spelling = if joined { format!("-z{keyword}") } else { "-z".into() };
    let mut operands = (!joined).then_some(keyword).into_iter().chain(std::iter::once("next.o"));
    let action = handle(
        &diagnostics,
        (&spelling, &spelling),
        &mut operands,
        State {
            gnu_pe_i386: None,
            input: &mut state.input,
            input_stack: &mut state.input_stack,
            common: &mut state.common,
            diagnostics: &mut state.diagnostics,
            elf_dynamic: &mut state.elf_dynamic,
            elf_layout: &mut state.elf_layout,
            elf_link: &mut state.elf_link,
            macho: &mut state.macho,
            optimization: &mut state.optimization,
            pe: &mut state.pe,
            pe_size_errors: &mut state.pe_size_errors,
        },
    )
    .unwrap();
    assert!(matches!(action, ParseAction::Handled));
    assert_eq!(operands.collect::<Vec<_>>(), ["next.o"]);

    let ignored = if lld { keyword == "execstack-if-needed" } else { keyword == "nognustack" };
    let mut expected = ZOptions::default();
    initial.apply(&mut expected);
    if !ignored {
        handle_z_with_warning(keyword, &mut expected, lld, |_| panic!("accepted keyword {keyword} was ignored"))
            .unwrap();
    }
    assert_eq!(Stack::read(&state.elf_link.z), Stack::read(&expected), "{spelling}, LLD={lld}, {initial:?}");

    let warnings = diagnostics.take_retained_warnings();
    if lld && ignored {
        assert_eq!(warnings, ["unknown -z value: execstack-if-needed"]);
    } else {
        assert!(warnings.is_empty(), "{warnings:?}");
    }
    if !lld && ignored {
        assert_eq!(state.elf_link.ignored_z, ["earlier", "nognustack"]);
    } else {
        assert_eq!(state.elf_link.ignored_z, ["earlier"]);
    }
}

#[test]
fn stack_spellings_dispatch_or_preserve_state_and_the_next_operand() {
    for permission in [None, Some(false), Some(true)] {
        for omit in [false, true] {
            for conditional in [false, true] {
                for size in [None, Some(0), Some(4096), Some(u64::MAX)] {
                    let initial = Stack { permission, omit, conditional, size };
                    for keyword in ["execstack", "noexecstack", "nognustack", "execstack-if-needed", "stack-size=4096"]
                    {
                        for lld in [false, true] {
                            for joined in [false, true] {
                                check_dispatch(lld, joined, keyword, initial);
                            }
                        }
                    }
                }
            }
        }
    }
}
