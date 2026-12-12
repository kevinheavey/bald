//! GNU ld 2.44 applies -nostdlib when SEARCH_DIR is parsed, including INCLUDE lookup.
use bald_args::ParseOutcome;
use std::ops::ControlFlow;

fn parse<'a>(words: &[&'a str]) -> bald_error_core::Result<ParseOutcome<'a>> {
    crate::support::driver("ld", words.iter().copied())
}

#[test]
fn nostdlib_suppresses_new_script_directories_but_keeps_earlier_ones() {
    let temp = tempfile::tempdir().unwrap();
    let library = temp.path().join("d");
    std::fs::create_dir(&library).unwrap();
    std::fs::write(library.join("nested.ld"), "SECTIONS { .text : { *(.text) } }\n").unwrap();
    let script = temp.path().join("main.ld");
    std::fs::write(&script, format!("SEARCH_DIR(\"{}\")\nINCLUDE nested.ld\n", library.display())).unwrap();
    let script = script.to_str().unwrap();
    assert!(parse(&["-nostdlib", "-T", script, "input.o"]).is_err());
    assert!(matches!(parse(&["-T", script, "-nostdlib", "input.o"]).unwrap(), ControlFlow::Continue(_)));
}
