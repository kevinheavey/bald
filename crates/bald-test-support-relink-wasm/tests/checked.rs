use std::path::PathBuf;

use bald_test_support_relink::session::fuzz;
use bald_test_support_relink_wasm::{PIE, PLAIN, ROOMY, RUST, SHARED, STATIC, THREADS, UNITS, WIDE, Wasm};

/// Histories of edits, each relink held against the Lean checkers.
/// `verification/wasm_link_histories.py` runs it.
#[test]
#[ignore = "requires BALD_TEST_LINKER, compiled Lean checkers, Clang and Node"]
fn relinks_pass_the_checkers() {
    let linker = PathBuf::from(std::env::var_os("BALD_TEST_LINKER").expect("BALD_TEST_LINKER"));
    assert!(std::env::var_os("BALD_RELINK_FUZZ_LEAN").is_some(), "BALD_RELINK_FUZZ_LEAN names no directory");
    let only = std::env::var("BALD_RELINK_FUZZ_VARIANT").ok();
    std::thread::scope(|scope| {
        for variant in [STATIC, ROOMY, PLAIN, UNITS, RUST, SHARED, PIE, THREADS, WIDE] {
            if only.as_ref().is_none_or(|name| *name == variant.name) {
                let roomy = [ROOMY.name, PLAIN.name, UNITS.name, RUST.name].contains(&variant.name);
                let wasm = Wasm::new(linker.clone(), variant).expect("Clang and llvm-ar");
                // Only these take re-placing patches, where most bugs were.
                let (seeds, steps) = if roomy { (3, 60) } else { (1, 25) };
                scope.spawn(move || fuzz(&wasm, seeds, steps));
            }
        }
    });
}
