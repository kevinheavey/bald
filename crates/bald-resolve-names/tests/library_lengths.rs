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
        assert_eq!(find(&[9; 11]), None);
        assert_eq!(find(&[8; 75]), None);
    }
    names.remove_mapped(1, 8, 5);
    names.remove_mapped(1, 9, 5);
    let lookup = names.filter_lengths(|name| Some(name.len()));
    assert_eq!(lookup(&[0; 3]), Some(3));
    assert_eq!(lookup(&[0; 11]), None);
    assert_eq!(lookup(&[0; 75]), None);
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
}
