use bald_name_table::hash_bytes as hash;
use bald_pe_names::names::{IdItem, Key, NONE, NameMap};

#[test]
fn remapping_preserves_partition_lookup_and_filters_values() {
    for count in [0usize, 17, 17000] {
        let names: Vec<_> = (0..count).map(|i| format!("remapped-{i}").into_bytes()).collect();
        let groups = vec![names.iter().enumerate().map(|(i, name)| (name.as_slice(), i)).collect()];
        let mut mapped = bald_test_support_par::par(|par| {
            let original = NameMap::from_groups(par, &groups, |_, _| {});
            let item = |&(name, value)| IdItem { name, id: NONE, value };
            let items: Vec<_> = groups[0].iter().chain(&[(&b"remapped-3"[..], 99)]).map(item).collect();
            let named = NameMap::from_named(par, &[&items[..], &items]);
            assert!(groups[0].iter().all(|(name, value)| named.get(name) == Some(value)));
            original.filter_map(par, |value| (value % 2 == 0).then_some(value as u64 * 3))
        });
        for (i, name) in names.iter().enumerate() {
            assert_eq!(mapped.get(name).copied(), (i % 2 == 0).then_some(i as u64 * 3));
        }
        assert_eq!(mapped.len(), count.div_ceil(2));
        mapped.insert(b"synthetic", 42);
        assert_eq!(mapped.get(b"synthetic"), Some(&42));
    }
}

/// With `FxHasher`, each was compared with all before it.
#[test]
fn names_with_one_fx_hash_do_not_make_a_list() {
    // The second word cancels a constant of `FxHasher`'s, and with it the first.
    let name = |i: usize| [format!("{i:08}").as_bytes(), &0xa409_3822_299f_31d0u64.to_le_bytes(), &[b'x'; 17]].concat();
    let names: Vec<_> = (0..300_000).map(name).collect();
    let groups = [names.iter().enumerate().map(|(i, name)| (name.as_slice(), i)).collect()];
    let map = bald_test_support_par::par(|par| NameMap::from_groups(par, &groups, |_, _| panic!("no name repeats")));
    assert!(names.iter().enumerate().all(|(i, name)| map.get(name) == Some(&i)));
}

struct Table(Vec<Vec<u8>>);
impl bald_coff::SymbolNames for Table {
    fn table(&self) -> u64 {
        7
    }
    fn count(&self) -> usize {
        self.0.len()
    }
    fn lookup(&self, name: &[u8]) -> Option<usize> {
        self.0.iter().position(|known| known == name)
    }
    fn name(&self, id: usize) -> Option<&[u8]> {
        self.0.get(id).map(Vec::as_slice)
    }
    fn hash(&self, id: usize) -> Option<u64> {
        self.0.get(id).map(|name| hash(name))
    }
}

#[test]
fn id_lookups_follow_inserts_and_removals() {
    let known: Vec<Vec<u8>> = (0..40).map(|i| format!("known-{i}").into_bytes()).collect();
    let table = Table(known.clone());
    let extra = b"not-in-table".to_vec();
    let groups = vec![
        (0..20)
            .map(|i| IdItem { name: known[i].as_slice(), id: if i % 3 == 0 { i as u32 } else { NONE }, value: i })
            .collect::<Vec<_>>(),
        vec![
            IdItem { name: known[5].as_slice(), id: 5, value: 99 },
            IdItem { name: extra.as_slice(), id: NONE, value: 7 },
        ],
    ];
    let mut map = bald_test_support_par::par(|par| NameMap::from_groups_with_ids(par, groups, &table));
    let agree = |map: &NameMap<'_, usize>| {
        for (id, name) in known.iter().enumerate() {
            assert_eq!(map.get_at(Some(id), || name), map.get(name), "{id}");
        }
        assert_eq!(map.get_at(None, || &extra), Some(&7));
    };
    agree(&map);
    // The first definition wins, and only it is listed.
    assert_eq!(map.get(&known[5]), Some(&5));
    assert_eq!((map.len(), map.entries().count(), map.values_mut().count()), (21, 21, 21));
    map.insert(&known[30], 30);
    map.insert_if_absent(&known[3], 1000);
    map.insert(&known[4], 44);
    map.remove(&known[6]);
    agree(&map);
    assert_eq!(map.get_at(Some(4), || &known[4]), Some(&44));
    assert_eq!(map.get_at(Some(6), || &known[6]), None);
    assert_eq!(map.id_table(), Some(7));
    assert_eq!((map.len(), map.values().count()), (21, 21));
    let mapped = bald_test_support_par::par(|par| map.filter_map(par, |value| (value != 44).then_some(value)));
    assert_eq!((mapped.len(), mapped.get(&known[30]), mapped.get(&known[4])), (20, Some(&30), None));
}

#[test]
fn distinct_names_come_from_the_table_where_it_has_them() {
    let known: Vec<Vec<u8>> = (0..9).map(|i| format!("known-{i}").into_bytes()).collect();
    let table = Table(known.clone());
    let from_table = |id| IdItem { name: b"", id, value: id };
    let groups = vec![vec![from_table(4), from_table(1)], vec![IdItem { name: b"other", id: NONE, value: 40 }]];
    let map = bald_test_support_par::par(|par| NameMap::from_distinct(par, groups, &table));
    let mut entries: Vec<_> = map.entries().map(|(name, &value)| (name, value)).collect();
    entries.sort_unstable();
    assert_eq!(entries, [(&b"known-1"[..], 1), (b"known-4", 4), (b"other", 40)]);
    assert_eq!((map.get(b"known-4"), map.get(b"known-2"), map.get(b"other")), (Some(&4), None, Some(&40)));
    assert_eq!(map.get_at(Some(1), || b""), Some(&1));
}

#[test]
fn repeated_names_merge_in_order() {
    let table = Table((0..3).map(|i| vec![b'a' + i]).collect());
    let item = |name: &'static [u8], id, value| IdItem { name, id, value };
    let groups = vec![
        vec![item(b"a", 0, 1), item(b"z", NONE, 2), item(b"b", NONE, 3)],
        vec![item(b"b", 1, 4), item(b"a", NONE, 5), item(b"z", NONE, 6), item(b"a", 0, 7)],
    ];
    let merge = |old: &mut u64, new| *old = *old * 10 + new;
    let map = bald_test_support_par::par(|par| NameMap::from_groups_merging(par, groups, &table, merge));
    assert_eq!([&b"a"[..], b"b", b"c", b"z"].map(|name| map.get(name).copied()), [Some(157), Some(34), None, Some(26)]);
    assert_eq!(map.len(), 3);
}

#[test]
fn late_synthetic_names_grow_tables_and_obey_replacement_policy() {
    let names: Vec<_> = (0..10000).map(|i| format!("late-{i}").into_bytes()).collect();
    let mut map = bald_test_support_par::par(|par| NameMap::from_groups(par, &[], |_: &mut usize, _| {}));
    assert!(map.is_empty());
    for (i, name) in names.iter().enumerate() {
        map.insert_if_absent(name, i);
        map.insert_if_absent(name, usize::MAX);
    }
    for (i, name) in names.iter().enumerate() {
        assert_eq!(map.get(name), Some(&i));
    }
    map.insert(&names[17], 23);
    assert_eq!(map.get(&names[17]), Some(&23));
    assert_eq!(map.len(), names.len());
    assert!(!map.contains_key(b"missing"));
}

#[test]
fn keyed_definitions_merge_by_id_or_name() {
    for count in [3u32, 700, 40_000] {
        let name = |id: u32| format!("name-{}", id / 2).into_bytes();
        let names: Vec<Vec<u8>> = (0..count).map(name).collect();
        // Every other key is an ID; each occurs in two groups.
        let key = |at: u32| if at.is_multiple_of(2) { Key::Id(at / 2) } else { Key::Name(&names[at as usize]) };
        let groups: Vec<Vec<_>> = (0..2).map(|_| (0..count).map(|at| (key(at), at)).collect()).collect();
        let mut map = bald_test_support_par::par(|par| NameMap::from_keyed(par, &groups, |old, new| *old += new));
        assert_eq!(map.len(), count as usize);
        assert!((0..count).all(|at| map.get_mut_keyed(key(at)).copied() == Some(2 * at)), "{count}");
        assert!(map.get_mut_keyed(Key::Id(count)).is_none() && map.get_mut_keyed(Key::Name(b"")).is_none());
    }
}
