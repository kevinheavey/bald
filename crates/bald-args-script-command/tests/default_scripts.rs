#![cfg(kani)]

use bald_args_script_command::{State, apply, finish_default};
use bald_args_state::{ParseState, PrintRequest};
use std::mem::ManuallyDrop;
use std::path::{Path, PathBuf};

fn step(trace: &mut u64, path: &str, interpreted: bool) -> anyhow::Result<()> {
    let n = match path {
        "a" => 1,
        "b" => 2,
        "x" => 3,
        "e" => 4,
        _ => panic!("unexpected script"),
    };
    *trace = (*trace << 4) | (n + if interpreted { 4 } else { 0 });
    if path == "x" { Err(anyhow::Error::msg("missing script")) } else { Ok(()) }
}

pub fn readable(
    root: Option<&Path>,
    path: &str,
    dirs: &[PathBuf],
    trace: &mut u64,
    remap: Option<&bald_args_elf::InputRemap>,
) -> anyhow::Result<()> {
    assert!(root.is_none() && dirs.is_empty() && remap.is_none());
    step(trace, path, false)
}

// This history has at most one unreadable path. Executable cases compare multi-file diagnostics.
pub fn single_error(mut errors: Vec<anyhow::Error>) -> anyhow::Error {
    assert_eq!(errors.len(), 1);
    errors.pop().unwrap()
}

pub fn discard_error(_: &mut anyhow::Error) {}

pub fn interpret<const DEFAULT: bool>(state: &mut State<'_, '_>, path: &str) -> anyhow::Result<()> {
    step(&mut state.common.aux_hash, path, true)
}

fn option(state: &mut ParseState<'_>, path: &str, default: bool) {
    let view = State {
        input: &mut state.input,
        common: &mut state.common,
        elf_dynamic: &mut state.elf_dynamic,
        elf_link: &mut state.elf_link,
        script: &mut state.script,
    };
    assert!(apply(view, path, default).is_ok());
}

#[kani::proof]
#[kani::stub(bald_args_script::check_default_path, readable)]
#[kani::stub(bald_args_script_command::apply_now, interpret)]
#[kani::stub(bald_args_script_command::path_errors, single_error)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard_error)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(4)]
fn superseded_default_scripts_are_checked_by_lld_and_only_the_winner_is_interpreted() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let (lld, explicit, replaces, absent, info): (bool, bool, bool, bool, bool) = kani::any();
    state.set_lld(lld, Vec::new());
    state.common.aux_hash = 0;
    option(&mut state, if absent { "x" } else { "a" }, true);
    if explicit {
        option(&mut state, "e", false);
        // The script reader sets this flag when its commands replace the default layout.
        state.script.search_dirs.1 = replaces;
    }
    option(&mut state, "b", true);
    if info {
        state.common.deferred_print = Some(if kani::any() { PrintRequest::Help } else { PrintRequest::Version });
    }
    let before = if explicit { 8 } else { 0 };
    assert_eq!(state.common.aux_hash, before);
    let result = ManuallyDrop::new(finish_default(&mut state));
    assert_eq!(result.is_err(), lld && !info && absent);
    let suppressed = explicit && (lld || replaces);
    let mut expected = before;
    if !(lld && info) {
        if lld {
            expected = (expected << 4) | if absent { 3 } else { 1 };
        }
        if lld && (absent || suppressed) {
            expected = (expected << 4) | 2;
        } else if !suppressed {
            expected = (expected << 4) | 6;
        }
    }
    assert_eq!(state.common.aux_hash, expected);
    assert!(finish_default(&mut state).is_ok());
    assert_eq!(state.common.aux_hash, expected);
    kani::cover!(lld && absent && result.is_err());
    kani::cover!(!lld && explicit && !replaces && result.is_ok());
    kani::cover!(lld && explicit && !info && !absent && result.is_ok());
    kani::cover!(lld && absent && info && result.is_ok());
}

pub fn insert_or_replace(
    path: &str,
    state: bald_args_script::LinkerScriptState<'_, '_>,
    _: bald_args_script::ScriptInputMode,
) -> anyhow::Result<()> {
    assert!(!state.lld);
    match path {
        "i" => state.sections.get_or_insert_with(Default::default).inserts.push(bald_script_decls::Insert {
            after: true,
            section: ".text".into(),
            start: 0,
            end: 0,
        }),
        "r" => state.search_dirs.1 = true,
        _ => panic!("unexpected fixture"),
    }
    Ok(())
}

pub fn no_command_definitions(state: &mut bald_args_state::ElfDynamicState) {
    assert!(state.defsyms.is_empty() && state.defsym_aliases.is_empty() && state.defsym_exprs.is_empty());
}

pub fn empty_layout(sections: &mut bald_script_sections::Sections) {
    assert!(sections.commands().is_empty());
}

fn anchor_step(prior_insert: bool, prior_replace: bool, inserting: bool) -> bool {
    let mut state = ManuallyDrop::new(ParseState::default());
    state.set_lld(false, Vec::new());
    let prior_after = kani::any();
    state.script.search_dirs.1 = prior_replace;
    if prior_insert || prior_replace {
        let sections = state.script.script_sections.get_or_insert_with(Default::default);
        if prior_insert {
            sections.inserts.push(bald_script_decls::Insert {
                after: prior_after,
                section: ".old".into(),
                start: 0,
                end: 0,
            });
        }
        sections.pending_inserts = prior_insert && prior_replace;
    }
    option(&mut state, if inserting { "i" } else { "r" }, false);
    let sections = state.script.script_sections.as_ref().unwrap();
    assert_eq!(sections.inserts.len(), usize::from(prior_insert) + usize::from(inserting));
    let replaced = prior_replace || !inserting;
    assert_eq!(sections.pending_inserts, replaced && (prior_insert || inserting));
    let index = usize::from(kani::any::<u8>());
    if let Some(anchor) = sections.inserts.get(index) {
        let old = prior_insert && index == 0;
        assert_eq!(anchor.after, !old || prior_after);
        let expected: &[u8] = if old { b".old" } else { b".text" };
        let name = anchor.section.as_bytes();
        assert_eq!(name.len(), expected.len());
        let byte = usize::from(kani::any::<u8>());
        if byte < name.len() {
            assert_eq!(name[byte], expected[byte]);
        }
    }
    sections.pending_inserts
}

#[kani::proof]
#[kani::stub(bald_args_defsym_order::implicit::before_script, no_command_definitions)]
#[kani::stub(bald_script_sections::Sections::rebuild, empty_layout)]
#[kani::stub(bald_args_script::apply_linker_script, insert_or_replace)]
#[kani::unwind(3)]
fn directive_only_replacements_require_resolution_of_retained_gnu_insert_anchors() {
    let after_insert = anchor_step(true, false, false);
    let after_both = anchor_step(true, true, false);
    let first = anchor_step(false, false, false);
    let repeated = anchor_step(false, true, false);
    kani::cover!(after_insert && after_both && !first && !repeated, "replacement resolves retained anchors");
}

#[kani::proof]
#[kani::stub(bald_args_defsym_order::implicit::before_script, no_command_definitions)]
#[kani::stub(bald_script_sections::Sections::rebuild, empty_layout)]
#[kani::stub(bald_args_script::apply_linker_script, insert_or_replace)]
#[kani::unwind(3)]
fn a_named_gnu_insertion_uses_anchors_from_the_selected_layout() {
    let after_replace = anchor_step(false, true, true);
    let after_both = anchor_step(true, true, true);
    let first = anchor_step(false, false, true);
    let repeated = anchor_step(true, false, true);
    kani::cover!(after_replace && after_both && !first && !repeated, "insertions follow the active layout");
}
