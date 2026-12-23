use std::path::PathBuf;

use bald_test_support_relink::session::fuzz;
use bald_test_support_relink_macho::Macho;

/// Histories of edits, each relink held against the Lean checkers.
/// `verification/macho_link_histories.py` runs it.
#[test]
#[ignore = "requires BALD_TEST_LINKER, compiled Lean checkers and Clang"]
fn relinks_pass_the_checkers() {
    let linker = PathBuf::from(std::env::var_os("BALD_TEST_LINKER").expect("BALD_TEST_LINKER"));
    assert!(std::env::var_os("BALD_RELINK_FUZZ_CHECKER").is_some(), "BALD_RELINK_FUZZ_CHECKER names no checkers");
    let arm64 = Macho::new(linker).expect("Clang and the LLVM tools");
    let x86_64 = arm64.clone().x86_64();
    std::thread::scope(|scope| {
        for macho in [
            arm64.clone().units(),
            arm64.clone().cxx(),
            arm64.cxx().dylib(),
            x86_64.clone(),
            x86_64.clone().cxx(),
            x86_64.cxx().dylib(),
        ] {
            scope.spawn(move || fuzz(&macho, 1, 60));
        }
    });
}
