//! A Mach-O executable that Cargo links as a test, bench or build script
//! keeps the relink cache but not the incremental layout by default.

use bald_args_diagnostics::Diagnostics;
use bald_args_incremental::{Hints, cargo_test_or_script};
use std::ffi::OsStr;
use std::ops::ControlFlow;

fn incremental(program: &str, flags: &[&str], cargo_test_or_script: bool) -> bool {
    let hints = Hints { cargo_test_or_script, ..Hints::default() };
    let (ControlFlow::Continue(args), _) = bald_test_support_par::par(|par| {
        bald_args::parse_link(
            par,
            &Diagnostics::default(),
            flags.iter().copied(),
            Some(OsStr::new(program)),
            hints,
            &mut None.into(),
            false,
        )
    })
    .unwrap() else {
        panic!("expected link arguments")
    };
    args.elf.linking.incremental
}

const EXECUTABLE: &[&str] = &["-arch", "arm64", "-platform_version", "macos", "11.0.0", "11.0.0", "main.o"];
const DYLIB: &[&str] = &["-dylib", "-arch", "arm64", "-platform_version", "macos", "11.0.0", "11.0.0", "main.o"];

#[test]
fn cargo_tests_and_build_scripts_link_mach_o_executables_without_the_layout() {
    assert!(incremental("ld64.lld", EXECUTABLE, false));
    assert!(!incremental("ld64.lld", EXECUTABLE, true));
    let explicit = [&["--incremental"], EXECUTABLE].concat();
    assert!(incremental("ld64.lld", &explicit, true));
}

#[test]
fn the_cargo_default_leaves_libraries_and_other_formats_alone() {
    assert!(incremental("ld64.lld", DYLIB, true));
    assert!(incremental("ld.lld", &["main.o"], true));
}

#[test]
fn cargo_sets_the_binary_name_only_for_binaries_and_examples() {
    let name = Some(OsStr::new("parse"));
    assert!(cargo_test_or_script(name, false), "a test or bench");
    assert!(!cargo_test_or_script(name, true), "a binary or example");
    assert!(cargo_test_or_script(Some(OsStr::new("build_script_build")), false));
    assert!(cargo_test_or_script(Some(OsStr::new("build_script_main")), true));
    assert!(!cargo_test_or_script(None, false), "not a Cargo build");
}
