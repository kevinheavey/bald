#![cfg(kani)]

use bald_wasm_options::Options;
use bald_wasm_output_kind::OutputKind;
use std::mem::ManuallyDrop;

mod support;

const CTORS: &str = "__wasm_call_ctors";
const OTHER: &str = "__wasm_call_dtors";

fn names(events: [u8; 2]) -> Vec<String> {
    let mut list = Vec::with_capacity(2);
    for event in events {
        match event {
            0 => list.push(CTORS.to_owned()),
            1 => list.push(OTHER.to_owned()),
            _ => (),
        }
    }
    list
}

#[kani::proof]
#[kani::unwind(20)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, support::FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
fn explicit_constructor_dispatch_controls_the_destructor_archive_root() {
    // The entry resolver has its own proof. Start here with the policy delivered to the backend.
    let mode = kani::any::<u8>();
    let mut opts = ManuallyDrop::new(Options::default());
    opts.module.kind = match mode {
        0 => OutputKind::Executable,
        1 => OutputKind::Pie,
        2 => OutputKind::Shared,
        3 => OutputKind::Relocatable,
        _ => OutputKind::RelocatableShared,
    };
    let entry = kani::any::<u8>();
    opts.module.entry = match entry {
        0 => None,
        1 => Some(CTORS.into()),
        _ => Some(OTHER.into()),
    };
    opts.export_all = kani::any();
    opts.export_dynamic = kani::any();
    let used: bool = kani::any();
    let required: [u8; 2] = kani::any();
    let optional: [u8; 2] = kani::any();
    opts.exports = names(required);
    opts.export_if_defined = names(optional);
    let explicit = required.contains(&0) || optional.contains(&0);
    let owns_dispatch = mode <= 1 && !used && entry != 1 && !explicit;
    assert_eq!(opts.command_dtors(used), owns_dispatch);
    kani::cover!(opts.export_all && opts.export_dynamic && owns_dispatch);
    kani::cover!(mode == 1 && optional == [1, 0] && !used && !required.contains(&0) && entry != 1);
    kani::cover!(mode == 0 && entry == 1 && !explicit && !used);
}
