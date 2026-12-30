use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_resolve_names::{KeyProbe, KeyedNames, NameIndex, Shard};

#[test]
fn lengths_follow_the_index_including_aliases_and_removals() {
    let storage = LinkStorage::new();
    let shard = || Shard::new_in(ArenaAlloc::new(&storage));
    let mut names = NameIndex::new(vec![shard(), shard()], None);
    names.insert_new(0, 7, 3, 5);
    // Two additional spellings of global 5, in a different shard.
    names.insert_new(1, 8, 11, 5);
    names.insert_new(1, 9, 75, 5);
    {
        let find = names.filter_lengths(|name| names.find(1, 0, name[0] as u64, name.len()));
        assert_eq!(find(&[8; 11]), Some(5));
        assert_eq!(find(&[9; 75]), Some(5));
        let probe = names.filter_lengths(|name| Some(name.len()));
        assert_eq!(probe(&[0; 75]), Some(75));
        assert_eq!(probe(&[0; 139]), None);
        assert_eq!(find(&[9; 11]), None);
        assert_eq!(find(&[8; 75]), None);
    }
    names.remove_mapped(1, 8, 5);
    names.remove_mapped(1, 9, 5);
    let lookup = names.filter_lengths(|name| Some(name.len()));
    assert_eq!(lookup(&[0; 3]), Some(3));
    assert_eq!(lookup(&[0; 11]), None);
    assert_eq!(lookup(&[0; 75]), None);
    assert_eq!(lookup(&[0; 67]), None);
}

struct Probe;

impl KeyProbe for Probe {
    fn key(&self, _: u64, _: u64, len: usize) -> Option<usize> {
        (len == 75).then_some(1)
    }
}

#[test]
fn the_key_probe_can_answer_a_length_absent_from_every_shard() {
    let storage = LinkStorage::new();
    let keyed = KeyedNames::new(&Probe, vec![7], vec![1]);
    let names = NameIndex::new(vec![Shard::new_in(ArenaAlloc::new(&storage))], Some(keyed));
    let find = names.filter_lengths(|name| names.find(0, 0, 0, name.len()));
    assert_eq!(find(&[0; 75]), Some(7));
    assert_eq!(find(&[0; 11]), None);
    let routed = names.filter_by_shard(|_| 0, |_| 0, |h, n| names.find(0, h, 0, n.len()));
    assert_eq!(routed(&[0; 75]), Some(7));
}

#[test]
fn the_length_cutoff_counts_entries_across_shards() {
    let storage = LinkStorage::new();
    let shard = || Shard::new_in(ArenaAlloc::new(&storage));
    let mut names = NameIndex::new(vec![shard(), shard()], None);
    for id in 0..1024 {
        names.insert_new(id as usize % 2, id.into(), 3, id);
    }
    {
        let probe = names.filter_lengths(|name| Some(name.len()));
        assert_eq!(probe(&[0; 3]), Some(3));
        assert_eq!(probe(&[0; 67]), None);
    }
    names.insert_new(0, 1024, 3, 1024);
    let probe = names.filter_lengths(|name| Some(name.len()));
    assert_eq!(probe(&[0; 67]), Some(67));
    assert_eq!(probe(&[0; 68]), Some(68));
    let routed = names.filter_by_shard(|_| 0, |_| 0, |_, name| Some(name.len()));
    assert_eq!(routed(&[0; 68]), Some(68));
}

#[test]
fn routed_lookups_check_the_shard_before_confirming_a_name() {
    let storage = LinkStorage::new();
    let shard = || Shard::new_in(ArenaAlloc::new(&storage));
    let mut names = NameIndex::new(vec![shard(), shard()], None);
    names.insert_new(0, 7, 3, 5);
    names.insert_new(1, 8, 11, 5);
    let probe = names.filter_by_shard(
        |name| u64::from(name[0]),
        |hash| hash as usize & 1,
        |hash, name| Some((hash, name.len())),
    );
    assert_eq!(probe(&[0; 3]), Some((0, 3)));
    assert_eq!(probe(&[1; 3]), None);
    assert_eq!(probe(&[0; 11]), None);
    assert_eq!(probe(&[1; 11]), Some((1, 11)));
    // No length-zero spelling is present, so the route above cannot read name[0].
    assert_eq!(probe(&[]), None);
}

#[test]
fn overlapping_shard_and_length_bits_still_use_the_exact_index() {
    let storage = LinkStorage::new();
    let maps = (0..17).map(|_| Shard::new_in(ArenaAlloc::new(&storage))).collect();
    let mut names = NameIndex::new(maps, None);
    names.insert_new(0, 88, 9, 3);
    names.insert_new(16, 88, 265, 4);
    let find = names.filter_by_shard(
        |name| u64::from(name[0]),
        |hash| hash as usize,
        |hash, name| names.find(hash as usize, hash, 88, name.len()),
    );
    assert_eq!(find(&[0; 9]), Some(3));
    assert_eq!(find(&[16; 265]), Some(4));
    assert_eq!(find(&[0; 265]), None);
    assert_eq!(find(&[16; 9]), None);
}

#[test]
fn a_frequent_length_falls_back_to_the_index() {
    let storage = LinkStorage::new();
    let maps = (0..6).map(|_| Shard::new_in(ArenaAlloc::new(&storage))).collect();
    let mut names = NameIndex::new(maps, None);
    for shard in 0..5 {
        names.insert_new(shard, shard as u64, 10, shard as u32);
    }
    let probe = names.filter_by_shard(|_| 5, |_| 5, |_, name| Some(name.len()));
    assert_eq!(probe(&[0; 10]), Some(10));
    assert_eq!(probe(&[0; 9]), None);
    let lookup = names.filter_by_shard(|_| 5, |_| 5, |hash, name| names.find(5, hash, 5, name.len()));
    assert_eq!(lookup(&[0; 10]), None);
}

#[test]
fn batch_lookup_filters_before_routing_and_falls_back_for_aliases() {
    use std::cell::Cell;
    let storage = LinkStorage::new();
    let mut names = NameIndex::new(vec![Shard::new_in(ArenaAlloc::new(&storage))], None);
    let long = [b'q'; 259];
    let spellings: &[&[u8]] = &[b"", b"x", b"one", b"two", b"foo@@V", b"\xff", &long];
    let confirm = |name: &[u8]| name.iter().fold(0u64, |code, b| code.wrapping_mul(251).wrapping_add(u64::from(*b)));
    let spelling = |i: usize| spellings.get(i).copied();
    let routed = Cell::new(0);
    let route = |_: &[u8]| {
        routed.set(routed.get() + 1);
        0
    };
    for (i, name) in spellings.iter().enumerate() {
        names.insert_new(0, confirm(name), name.len(), i as u32);
    }
    {
        let lookup = names.batch_lookup(spelling, route, |_| 0, confirm, |i| i as usize);
        for (i, name) in spellings.iter().enumerate() {
            assert_eq!(lookup(name), Some(i));
        }
        let before = routed.get();
        assert_eq!(lookup(b"xxx"), None);
        assert_eq!(lookup(b"zz"), None);
        assert_eq!(routed.get(), before);
    }
    for alias in [b"foo".as_slice(), b"second"] {
        names.insert_new(0, confirm(alias), alias.len(), 4);
        {
            let lookup = names.batch_lookup(spelling, route, |_| 0, confirm, |i| i);
            assert_eq!(lookup(alias), Some(4));
            assert_eq!(lookup(spellings[4]), Some(4));
        }
        names.remove_mapped(0, confirm(alias), 4);
    }
    names.insert_new(0, confirm(b"missing"), 7, 99);
    assert_eq!(names.batch_lookup(spelling, route, |_| 0, confirm, |i| i)(b"missing"), Some(99));
}

#[test]
fn a_large_batch_index_limits_the_names_revisited() {
    use std::cell::Cell;
    let storage = LinkStorage::new();
    let mut names = NameIndex::new(vec![Shard::new_in(ArenaAlloc::new(&storage))], None);
    let long = vec![b'q'; 65537];
    let calls = Cell::new(0);
    let spelling = |_: usize| Some(long.as_slice());
    let confirm = |_: &[u8]| {
        calls.set(calls.get() + 1);
        0
    };
    names.insert_new(0, 0, long.len(), 0);
    {
        let lookup = names.batch_lookup(spelling, |_| 0, |_| 0, confirm, |i| i);
        assert_eq!(calls.get(), 0);
        assert_eq!(lookup(&long), Some(0));
        assert_eq!(calls.get(), 1);
    }
    for i in 1..=1024 {
        names.insert_new(0, i, 1, i as u32);
    }
    let too_many = |_: usize| panic!("should not read names");
    assert_eq!(names.batch_lookup(too_many, |_| 0, |_| 0, confirm, |i| i)(&long), Some(0));
}
