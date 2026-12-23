//! How the parser's state reaches the rules in `src/precedence.rs`, which have
//! Lean proofs, for every combination that matters to them.
use bald_args_elf_formats::RawFormat;
use bald_args_state::ParseState;
use bald_script_decls::Insert;
use bald_script_types::{OutputFormat, OutputFormatEvent};

const BOTH: [bool; 2] = [false, true];

#[test]
fn an_entry_follows_its_option_then_the_scripts() {
    for lld in BOTH {
        for replaced in BOTH {
            for option in BOTH {
                for named in BOTH {
                    // No sections, sections, or sections that INSERT into the built-in layout.
                    for layout in 0..3 {
                        let mut state = ParseState::default();
                        state.set_lld(lld, Vec::new());
                        state.script.search_dirs.1 = replaced;
                        if option {
                            state.common.args.entry.set_cli("option", lld);
                        }
                        state.script.script_entry = named.then(|| b"\xffscript".to_vec().into());
                        if layout != 0 {
                            let sections = state.script.script_sections.get_or_insert_with(Default::default);
                            if layout == 2 {
                                sections.inserts.push(Insert::relative(0..1, true, ".text".into()).unwrap());
                            }
                        }
                        state.take_script_entry();
                        let expected: &[u8] = if option {
                            b"option"
                        } else if named && (lld || replaced || layout != 2) {
                            b"\xffscript"
                        } else if !named && !lld && layout == 1 {
                            b"start"
                        } else {
                            b"_start"
                        };
                        let context = (lld, replaced, option, named, layout);
                        assert_eq!(state.common.args.entry.as_bytes(), expected, "{context:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn the_first_script_format_and_the_last_option_select_the_writer() {
    let directive = |raw: bool, before_input| OutputFormatEvent {
        before_input,
        format: OutputFormat { names: vec![if raw { "binary" } else { "elf" }.into()] },
    };
    for lld in BOTH {
        for first in BOTH {
            for second in BOTH {
                for option in [None, Some(None), Some(Some(RawFormat::Binary))] {
                    let mut state = ParseState::default();
                    state.set_lld(lld, Vec::new());
                    state.optimization.args.oformat_explicit = option.is_some();
                    state.optimization.args.oformat = option.flatten();
                    state.script.format_events = vec![directive(first, 0), directive(second, 1)];
                    state.finish_output_format().unwrap();
                    let raw = match option {
                        None => first,
                        Some(None) => lld && first,
                        Some(Some(_)) => true,
                    };
                    let context = (lld, first, second, option.map(|format| format.is_some()));
                    assert!(state.optimization.args.oformat == raw.then_some(RawFormat::Binary), "{context:?}");
                    let targets: &[&str] = if first { &[] } else { &["elf"] };
                    assert_eq!(state.script.script_targets, targets, "{context:?}");
                }
            }
        }
    }
}
