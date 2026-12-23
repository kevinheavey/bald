use bald_input_types::GlobalId;
use bald_layout_types::ImportKind;
use bald_reloc_scan::import_filter::ImportFilter;

#[test]
fn disabled_reset_duplicates_and_collisions() {
    let mut filter = ImportFilter::default();
    assert!(filter.keys().is_none());
    filter.enable();
    let keys = filter.keys().unwrap();
    let id = GlobalId::from_u32(0);
    assert!(!keys.seen_or_insert(id, ImportKind::WeakCodeZero));
    assert!(keys.seen_or_insert(id, ImportKind::WeakCodeZero));
    let collision = (1u32..).find(|&v| (u64::from(v) << 4).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 57 == 0).unwrap();
    assert!(!keys.seen_or_insert(GlobalId::from_u32(collision), ImportKind::WeakCodeZero));
    assert!(!keys.seen_or_insert(id, ImportKind::WeakCodeZero));
    assert!(!keys.seen_or_insert(id, ImportKind::Got));
    filter.enable();
    assert!(!filter.keys().unwrap().seen_or_insert(id, ImportKind::WeakCodeZero));
    assert!(size_of::<ImportFilter>() <= 129 * size_of::<u64>());
}
