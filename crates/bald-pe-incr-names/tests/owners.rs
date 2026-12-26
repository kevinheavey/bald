use bald_cache_codec::Cursor;
use bald_pe_incr_model::Resolved;
use bald_pe_incr_names::{DefinitionOwner, Entry, Names};

#[test]
fn repeated_bindings_keep_their_provider_and_value() {
    use bald_pe_incr_names::dynamic::{Added, Binding};
    let target = Resolved::Defined { rva: 0x3008, out: 2 };
    let names = Names::record(
        [Entry::definition(5, 0x3008, 2, DefinitionOwner::new(1).unwrap()), Entry::unowned(7, target)].into_iter(),
    );
    let row = Binding::new::<false>(5, target);
    let mut first = Added::default();
    first.insert(row);
    assert!(first.unchanged(&names, |i| i == 1));
    assert!(!first.unchanged(&names, |i| i != 1));
    let mut retired = Added::from_sorted(vec![Binding::new::<false>(5, Resolved::Gone)]);
    retired.insert(row);
    assert!(!retired.unchanged(&names, |_| true));
    let mut added = Added::from_sorted(vec![row]);
    assert!(added.unchanged(&names, |_| true));
    added.insert(row);
    assert!(added.unchanged(&names, |_| true));
    added.insert(Binding::new::<true>(5, target));
    assert!(!added.unchanged(&names, |_| true));
    added.insert(Binding::new::<false>(5, Resolved::Gone));
    assert!(!added.unchanged(&names, |_| true));
    added.insert(row);
    assert!(added.unchanged(&names, |_| true));
    added.insert(Binding::new::<false>(7, target));
    assert!(!added.unchanged(&names, |_| true));
}

#[test]
fn borrowed_lookup_preserves_values_and_owner_tags_at_boundaries() {
    let entries = [
        Entry::definition(0, 0, u32::MAX, DefinitionOwner::new(0).unwrap()),
        Entry::definition(1, u64::MAX, 7, DefinitionOwner::new(0xfffffe).unwrap()),
        Entry::unowned(2, Resolved::Absolute(23)),
        Entry::unowned(3, Resolved::Address(37)),
        Entry::unowned(u128::MAX, Resolved::Gone),
    ];
    let table = Names::record(entries.iter().copied());
    let mut bytes = Vec::new();
    table.encode(&mut bytes);
    let mut c = Cursor::new(&bytes);
    let borrowed = Names::parse(&mut c).unwrap();
    assert!(c.is_done());
    assert_eq!(borrowed.iter().collect::<Vec<_>>(), entries.iter().map(|e| (e.key, e.resolved())).collect::<Vec<_>>());
    assert_eq!(borrowed.owner(0), Some(0));
    assert_eq!(borrowed.owner(1), Some(0xfffffe));
    assert_eq!(borrowed.owner(2), None);
    for (i, e) in entries.iter().enumerate() {
        assert_eq!(borrowed.owner(i), e.owner());
        assert_eq!(borrowed.search(e.key), Ok(i));
        assert_eq!(borrowed.get(i), Some((e.key, e.resolved())));
    }
    assert_eq!(borrowed.search(4), Err(4));
    assert!(borrowed.get(5).is_none());
    for end in 0..bytes.len() {
        assert!(Names::parse(&mut Cursor::new(&bytes[..end])).is_none());
    }
}
#[test]
fn malformed_order_and_nondefinition_owner_bits_are_rejected() {
    let table =
        Names::record([Entry::unowned(3, Resolved::Absolute(1)), Entry::unowned(2, Resolved::Gone)].into_iter());
    let mut bytes = Vec::new();
    table.encode(&mut bytes);
    assert!(Names::parse(&mut Cursor::new(&bytes)).is_none());
    let table = Names::record([Entry::unowned(3, Resolved::Absolute(1))].into_iter());
    bytes.clear();
    table.encode(&mut bytes);
    bytes[8 + 16 + 5] = 1;
    assert!(Names::parse(&mut Cursor::new(&bytes)).is_none());
}

#[test]
fn oversized_owner_cannot_alias_an_untracked_definition() {
    assert!(DefinitionOwner::new(0x00ff_ffff).is_none());
    assert!(DefinitionOwner::new(u32::MAX).is_none());
    let table = Names::record([Entry::unowned(1, Resolved::Defined { rva: 9, out: 4 })].into_iter());
    assert_eq!(table.owner(0), None);
}

#[test]
fn prefix_index_preserves_hits_and_insertion_points_in_dense_and_empty_buckets() {
    // A long run sharing one prefix, a gap, then many distinct prefixes.
    let mut keys: Vec<u128> = (0..4096).map(|i| 2 * i).collect();
    keys.extend((8192..16384u128).map(|i| i << 114));
    keys.push(u128::MAX);
    let original = Names::record(keys.iter().map(|&key| Entry::unowned(key, Resolved::Absolute(key as u64))));
    let mut bytes = Vec::new();
    original.encode(&mut bytes);
    let mut indexed = Names::parse(&mut Cursor::new(&bytes)).unwrap();
    indexed.index_prefixes();
    for &key in &keys {
        for wanted in [key.wrapping_sub(1), key, key.wrapping_add(1)] {
            assert_eq!(indexed.search(wanted), keys.binary_search(&wanted));
        }
    }
    for i in 0..65536u128 {
        let wanted = i << 112;
        assert_eq!(indexed.search(wanted), keys.binary_search(&wanted));
    }
    assert_eq!(indexed.bytes(), original.bytes());
}
