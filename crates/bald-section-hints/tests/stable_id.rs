use bald_section_hints::{Hinted, HintedName, NAMES};

/// `Hinted::of` reads the low byte for the name. The other bits vary too.
#[test]
fn parse_codes_recover_the_same_slot_in_layout() {
    let mut recovered = 0;
    for code in 0..=255 {
        for high in [0, 1 << 8, 1 << 29, 1 << 30, 1 << 31, !255] {
            let Some(decoded) = Hinted::of(code | high) else {
                assert!(code == 0 || code as usize > NAMES.len());
                continue;
            };
            let name = HintedName::from_output(decoded.output).unwrap();
            assert_eq!(name.index() + 1, code as usize);
            assert!(std::ptr::eq(name.bytes(), decoded.output));
            recovered += 1;
        }
    }
    assert_eq!(recovered, 6 * NAMES.len());
}

#[test]
fn substrings_and_foreign_names_cannot_select_another_slot() {
    for (i, bytes) in NAMES.iter().enumerate() {
        for start in 0..=bytes.len() {
            for end in start..=bytes.len() {
                let whole = start == 0 && end == bytes.len();
                let slot = HintedName::from_output(&bytes[start..end]).map(HintedName::index);
                assert_eq!(slot, whole.then_some(i), "{i} {start} {end}");
            }
        }
        // The same bytes at another address name no slot.
        let copy = bytes.to_vec();
        assert!(HintedName::from_output(&copy).is_none());
    }
    assert!(HintedName::from_output(&[0; 16]).is_none());
    assert!(HintedName::from_output(&[]).is_none());
}
