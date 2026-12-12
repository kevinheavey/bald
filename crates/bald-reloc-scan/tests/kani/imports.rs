// The caller packs a u32 global and at most four kind bits. This includes
// the all-zero pair, but the empty-slot marker u64::MAX is unreachable.
#[kani::proof]
#[kani::unwind(4)]
fn enabling_clears_every_import_slot() {
    let mut filter = ImportFilter::off();
    assert!(filter.keys().is_none());
    let slot = usize::from(kani::any::<u8>() & 127);
    let key = kani::any::<u64>() >> 28;
    let other = kani::any::<u64>() >> 28;
    kani::assume(key != other);
    filter.enable();
    let keys = filter.keys().unwrap();
    assert!(!keys.insert_at(slot, key));
    assert!(keys.insert_at(slot, key));
    assert!(!keys.insert_at(slot, other));
    assert!(!keys.insert_at(slot, key));
    filter.enable();
    let keys = filter.keys().unwrap();
    assert!(!keys.insert_at(slot, key));
    kani::cover!(key == 0 && slot == 0, "zero pair is a real demand");
    kani::cover!(key == (1 << 36) - 1 && slot == 127, "last slot is initialized");
}
