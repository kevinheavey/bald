//! WebAssembly relink differential fuzzing: generated programs, edited step by
//! step, and linked through a relink cache and from scratch after every
//! edit. See `bald-test-support-relink-wasm`, and the long mode in
//! `scripts/README.md`.

use bald_test_support_base::bald_executable;
use bald_test_support_relink::session::{fuzz, scenario};
use bald_test_support_relink_program::edits::Edit;
use bald_test_support_relink_wasm::{PIE, PLAIN, ROOMY, RUST, SHARED, STATIC, THREADS, UNITS, Variant, WIDE, Wasm};

fn run(variant: Variant, seeds: u64, steps: usize) {
    if let Some(wasm) = Wasm::new(bald_executable(), variant) {
        fuzz(&wasm, seeds, steps);
    }
}

#[test]
fn wasm_relinks_match_scratch_links() {
    run(STATIC, 3, 15);
}

#[test]
fn wasm_shared_relinks_match_scratch_links() {
    run(SHARED, 2, 12);
}

#[test]
fn wasm_pie_relinks_match_scratch_links() {
    run(PIE, 2, 12);
}

#[test]
fn wasm_threaded_relinks_match_scratch_links() {
    run(THREADS, 2, 12);
}

#[test]
fn wasm64_relinks_match_scratch_links() {
    run(WIDE, 2, 12);
}

#[test]
fn wasm_c_relinks_with_room_behave_as_scratch_links() {
    run(ROOMY, 3, 15);
}

#[test]
fn wasm_plain_c_relinks_with_room_behave_as_scratch_links() {
    run(PLAIN, 3, 15);
}

#[test]
fn wasm_codegen_unit_relinks_behave_as_scratch_links() {
    run(UNITS, 3, 15);
}

#[test]
fn wasm_rust_like_relinks_behave_as_scratch_links() {
    run(RUST, 3, 15);
}

const SCENARIO: &[Edit] = &[
    Edit::BodyConstant(0, 0),
    Edit::DataValues(0, 0),
    Edit::BodyResize(0, 0),
    Edit::GlobalResize(1, 0),
    Edit::AddFunc(0),
    Edit::RemoveFunc(1, 0),
    Edit::ToggleWeak(0, 0),
    Edit::AddOverride(1),
    Edit::Visibility(0, 0),
    Edit::ToggleArchive(1),
    Edit::DataValues(1, 0),
    Edit::Touch(0),
    Edit::Racy(0, 0),
    Edit::ToggleSymlink(0),
    Edit::BodyConstant(0, 0),
    Edit::Revert(0),
    Edit::ReorderUnits,
    // --incremental pads bodies so they can grow in place.
    Edit::LinkFlag(0),
    Edit::BodyResize(0, 0),
    Edit::BodyResize(1, 1),
    Edit::BodyConstant(0, 1),
    Edit::LinkFlag(1),
    Edit::BodyResize(0, 0),
    Edit::AddUnit,
    Edit::RemoveUnit(0),
];

#[test]
fn wasm_scenarios_match_scratch_links() {
    if let Some(wasm) = Wasm::new(bald_executable(), STATIC) {
        for seed in [201, 202] {
            eprintln!("{:?}", scenario(&wasm, seed, SCENARIO));
        }
    }
}

/// Data whose address the host knows only by its export moves with it.
const EXPORTED_DATA: &[Edit] = &[
    Edit::LinkFlag(8),
    Edit::Constructs(0, 0, 3),
    Edit::Constructs(0, 0, 15),
    Edit::Constructs(0, 0, 39),
    Edit::Constructs(0, 0, 23),
];

#[test]
fn wasm_exported_data_moves_match_scratch_links() {
    for variant in [UNITS, RUST] {
        if let Some(wasm) = Wasm::new(bald_executable(), variant) {
            for seed in [201, 202, 203] {
                eprintln!("{:?}", scenario(&wasm, seed, EXPORTED_DATA));
            }
        }
    }
}
