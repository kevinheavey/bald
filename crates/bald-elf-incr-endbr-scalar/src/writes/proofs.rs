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
