//! Which linker scripts a link reads, and what they leave of GNU ld's INSERT
//! commands. The rules for longer command lines are proved in
//! verification/aeneas/ScriptHistory.lean.
use bald_args_script_command::{State, apply, finish_default};
use bald_args_state::{ParseState, PrintRequest};
use std::path::PathBuf;

fn directory(name: &str) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&path).unwrap();
    path
}

fn option(state: &mut ParseState<'_>, path: &str, default: bool) {
    let view = State {
        input: &mut state.input,
        common: &mut state.common,
        elf_dynamic: &mut state.elf_dynamic,
        elf_link: &mut state.elf_link,
        script: &mut state.script,
    };
    apply(view, path, default).unwrap();
}

#[test]
fn superseded_default_scripts_are_checked_by_lld_and_only_the_winner_is_interpreted() {
    let directory = directory("default-scripts");
    let file = |name: &str, text: &str| {
        let path = directory.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_owned()
    };
    let first = [file("first", "ENTRY(first)"), directory.join("no-first").to_str().unwrap().to_owned()];
    let last = [file("last", "ENTRY(last)"), directory.join("no-last").to_str().unwrap().to_owned()];
    let augments = file("augments", "SECTIONS { .x : { *(.x) } } INSERT AFTER .text;");
    let replaces = file("replaces", "SECTIONS { .x : { *(.x) } }");
    for lld in [false, true] {
        for explicit in [None, Some(&augments), Some(&replaces)] {
            for missing in [[false, false], [false, true], [true, false], [true, true]] {
                for print in [None, Some(PrintRequest::Help), Some(PrintRequest::Version)] {
                    let mut state = ParseState::default();
                    state.set_lld(lld, Vec::new());
                    let first = &first[usize::from(missing[0])];
                    let last = &last[usize::from(missing[1])];
                    option(&mut state, first, true);
                    if let Some(path) = explicit {
                        option(&mut state, path, false);
                    }
                    option(&mut state, last, true);
                    assert!(state.script.script_entry.is_none());
                    let informs = lld && print.is_some();
                    state.common.deferred_print = print;
                    let result = finish_default(&mut state);

                    let suppressed = explicit.is_some_and(|path| lld || *path == replaces);
                    let mut unread = Vec::new();
                    if !informs {
                        if lld && missing[0] {
                            unread.push(first);
                        }
                        if (lld || !suppressed) && missing[1] {
                            unread.push(last);
                        }
                    }
                    let interpreted = !informs && !suppressed && unread.is_empty();
                    assert_eq!(result.is_err(), !unread.is_empty());
                    if let Err(error) = result {
                        let text = format!("{error:#}");
                        let named: Vec<_> = text.lines().collect();
                        assert_eq!(named.len(), unread.len(), "{text}");
                        for (line, path) in named.iter().zip(unread) {
                            assert!(line.contains(path.as_str()), "{text}");
                        }
                    }
                    let entry = state.script.script_entry.as_deref();
                    assert_eq!(entry, interpreted.then_some(&b"last"[..]));
                    assert!(finish_default(&mut state).is_ok());
                }
            }
        }
    }
}

#[test]
fn gnu_insertions_wait_for_an_anchor_once_a_script_replaces_the_layout() {
    let directory = directory("insert-anchors");
    // GNU ld refuses one name twice, so each position has its own files.
    let files = [0, 1, 2].map(|at| {
        let insert = directory.join(format!("insert{at}"));
        let replace = directory.join(format!("replace{at}"));
        std::fs::write(&insert, "SECTIONS { .x : { *(.x) } } INSERT AFTER .text;").unwrap();
        std::fs::write(&replace, "ENTRY(start)").unwrap();
        (insert, replace)
    });
    for length in 1..=3 {
        for history in 0..1 << length {
            let mut state = ParseState::default();
            state.set_lld(false, Vec::new());
            let (mut inserts, mut replaced) = (0, false);
            for (at, (insert, replace)) in files.iter().take(length).enumerate() {
                let inserting = history >> at & 1 == 1;
                option(&mut state, if inserting { insert } else { replace }.to_str().unwrap(), false);
                inserts += usize::from(inserting);
                replaced |= !inserting;
                let sections = state.script.script_sections.as_ref().unwrap();
                assert_eq!(sections.inserts.len(), inserts);
                assert!(sections.inserts.iter().all(|insert| insert.after() && insert.anchor_bytes() == b".text"));
                assert_eq!(sections.pending_inserts, replaced && inserts != 0);
            }
        }
    }
}
