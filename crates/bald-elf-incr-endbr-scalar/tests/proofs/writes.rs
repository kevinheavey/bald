use super::{changed_bytes, emit_fragments};
use bald_input_cache_patch::FieldTarget;

#[kani::proof]
#[kani::unwind(9)]
fn changed_bytes_checks_only_surviving_preimages() {
    let width = if kani::any() { 4 } else { 8 };
    let mask: u8 = kani::any();
    let stored: [u8; 8] = kani::any();
    let old: [u8; 8] = kani::any();
    let new: [u8; 8] = kani::any();
    let mut valid = true;
    for i in 0..width {
        if mask & (1 << i) != 0 && stored[i] != old[i] {
            valid = false;
        }
    }
    let changed = changed_bytes(mask, &stored[..width], &old, &new);
    assert_eq!(changed.is_some(), valid);
    if let Some(changed) = changed {
        let lane: usize = kani::any();
        kani::assume(lane < 8);
        assert_eq!(changed & (1 << lane) != 0, lane < width && mask & (1 << lane) != 0 && stored[lane] != new[lane]);
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn fragment_writes_cover_exactly_the_changed_bytes() {
    let width = if kani::any() { 4 } else { 8 };
    let offset: u64 = kani::any();
    // The caller checks the full field's output range before preparing repairs.
    kani::assume(offset.checked_add(width as u64).is_some());
    let changed: u8 = kani::any();
    kani::assume(u16::from(changed) < 1u16 << width);
    let new: [u8; 8] = kani::any();

    // Observe one arbitrary byte. Exact coverage and the value written at
    // that byte establish the result for every lane of the field.
    let lane: usize = kani::any();
    kani::assume(lane < width);
    let address = offset + lane as u64;
    let mut touched = false;
    let mut previous_end = offset;
    let mut count = 0;
    let result = emit_fragments(offset, changed, width, &new, |write| {
        let start = write.output_offset;
        let end = start.checked_add(u64::from(write.width)).unwrap();
        assert!(previous_end <= start && start < end && end <= offset + width as u64);
        assert!(matches!(write.target, FieldTarget::Section));
        previous_end = end;
        count += 1;
        if (start..end).contains(&address) {
            touched = true;
            assert_eq!(write.value.to_le_bytes()[(address - start) as usize], new[lane]);
        }
    });
    assert!(result.is_some());
    assert_eq!(touched, changed & (1 << lane) != 0);
    assert!(count <= width / 2);
    kani::cover!(count == 4, "alternating bytes require four disjoint writes");
}

// One four-byte relocation has some surviving lanes. A later overlapping
// write owns the others. Carry the actual image across both repairs and
// compare every byte with a fresh overlay, including adjacent guards.
#[kani::proof]
#[kani::unwind(5)]
fn stale_fragment_edit_cannot_poison_a_retry() {
    let mask: u8 = kani::any();
    kani::assume(mask > 0 && mask < 15);
    let stale: usize = kani::any();
    kani::assume(stale < 4);
    kani::assume(mask & (1 << stale) != 0);

    let background: [u8; 6] = kani::any();
    let fresh = |word: [u8; 8]| {
        let mut bytes = background;
        for i in 0..4 {
            if mask & (1 << i) != 0 {
                bytes[1 + i] = word[i];
            }
        }
        bytes
    };

    let mut old: [u8; 8] = kani::any();
    let mut image = fresh(old);
    let original = old[stale];
    for step in 0..2 {
        let new: [u8; 8] = kani::any();
        if step == 1 {
            let mut wrong = old;
            wrong[stale] ^= 1;
            let refused = changed_bytes(mask, &image[1..5], &wrong, &new);
            assert!(refused.is_none());
        }
        let changed = changed_bytes(mask, &image[1..5], &old, &new).unwrap();
        let mut count = 0;
        let expected = fresh(new);
        let mut touched = [false; 6];
        emit_fragments(1, changed, 4, &new, |write| {
            count += 1;
            assert!(matches!(write.target, FieldTarget::Section));
            let start = write.output_offset as usize;
            let width = usize::from(write.width);
            assert!(start >= 1 && width > 0 && start + width <= 5);
            for i in 0..width {
                assert!(!touched[start + i]);
                touched[start + i] = true;
                image[start + i] = write.value.to_le_bytes()[i];
            }
        })
        .unwrap();
        assert!(count <= 2);
        let before = fresh(old);
        assert_eq!(image[0], background[0]);
        assert_eq!(image[5], background[5]);
        for i in 1..5 {
            assert_eq!(touched[i], before[i] != expected[i]);
            assert_eq!(image[i], expected[i]);
        }
        kani::cover!(step == 1 && count == 2, "two separated writes on retry");
        kani::cover!(step == 1 && count == 0, "retry changes only overwritten lanes or nothing");
        kani::cover!(
            step == 1 && old[stale] != original && image[1 + stale] == original,
            "retry restores a changed byte"
        );
        old = new;
    }
}
