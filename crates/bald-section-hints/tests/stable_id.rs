#![cfg(kani)]
use bald_section_hints::{Hinted, HintedName, NAMES};

#[kani::proof]
fn parse_codes_recover_the_same_slot_in_layout() {
    let raw: u32 = kani::any();
    if let Some(decoded) = Hinted::of(raw) {
        let name = HintedName::from_output(decoded.output).unwrap();
        assert_eq!(name.index() + 1, (raw & 255) as usize);
        assert!(std::ptr::eq(name.bytes(), decoded.output));
    }
}

#[kani::proof]
fn substrings_and_foreign_names_cannot_select_another_slot() {
    let i: usize = kani::any();
    kani::assume(i < NAMES.len());
    let bytes = NAMES[i];
    let start: usize = kani::any();
    let end: usize = kani::any();
    kani::assume(start <= end && end <= bytes.len());
    let slice = &bytes[start..end];
    assert_eq!(HintedName::from_output(slice).map(HintedName::index), (start == 0 && end == bytes.len()).then_some(i));
    let foreign: [u8; 16] = kani::any();
    assert!(HintedName::from_output(&foreign).is_none());
}
