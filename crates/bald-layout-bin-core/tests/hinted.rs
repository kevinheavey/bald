#![cfg(kani)]

use bald_layout_bin_core::hinted::HintedSections;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::OutSecs;
use bald_layout_section_init::empty_section;
use bald_section_hints::{HintedName, NAMES};
use std::cell::Cell;

#[derive(Clone, Copy)]
struct Binding {
    name: HintedName,
    id: OutputSectionId,
    flags: u64,
    sh_type: u32,
}

thread_local! {
    static EXPECTED_LOOKUP: Cell<Option<Binding>> = const { Cell::new(None) };
}

// The ordinary resolver has one binding per name. Consume it on a miss
// so that an unexpected second slow lookup is observable.
#[allow(dead_code, reason = "called through kani::stub")]
fn ordinary_binding(_: &mut OutSecs, name: &[u8], flags: u64, sh_type: u32, lld: bool) -> OutputSectionId {
    let Some(binding) = EXPECTED_LOOKUP.take() else { panic!("unexpected ordinary lookup") };
    assert!(std::ptr::eq(name, binding.name.bytes()));
    assert_eq!((flags, sh_type, lld), (binding.flags, binding.sh_type, true));
    binding.id
}

#[kani::proof]
#[kani::stub(OutSecs::get_sec_for, ordinary_binding)]
#[kani::unwind(3)]
fn hinted_section_caches_and_reuses_ordinary_binding() {
    let first = kani::any_where(|i: &usize| *i < NAMES.len());
    let second = kani::any_where(|i: &usize| *i < NAMES.len() && *i != first);
    let sh_type = kani::any();
    let mut out = std::mem::ManuallyDrop::new(OutSecs::default());
    // Slot zero has the same type, so caching zero returns a valid but wrong section.
    out.secs.push(empty_section(b".other", 0, sh_type));
    let bindings = [(first, 1), (second, 2)].map(|(index, id)| {
        let name = HintedName::from_output(NAMES[index]).unwrap();
        let flags = kani::any();
        out.secs.push(empty_section(name.bytes(), flags, sh_type));
        Binding { name, id: OutputSectionId::from_u32(id), flags, sh_type }
    });

    let mut cache = HintedSections::new();
    for binding in bindings {
        EXPECTED_LOOKUP.set(Some(binding));
        assert_eq!(cache.section(&mut out, binding.name, binding.flags, sh_type), binding.id);
        assert!(EXPECTED_LOOKUP.get().is_none(), "a cold cache must use the ordinary lookup");
    }
    for binding in bindings {
        assert_eq!(cache.section(&mut out, binding.name, kani::any(), sh_type), binding.id);
    }
}
