use super::{decode, lookup};

// Names "a" and "ab" share a terminal node on the lookup path.
// Ask about every byte string of length zero through two.
#[kani::proof]
#[kani::unwind(4)]
fn lookup_agrees_with_enumeration_through_a_terminal_prefix() {
    let trie = [0, 1, b'a', 0, 5, 2, 0, 1, 1, b'b', 0, 12, 2, 4, 2, 0];
    let query: [u8; 2] = kani::any();
    let len = kani::any_where(|&n: &usize| n <= 2);
    let name = &query[..len];
    let entries = decode(&trie).unwrap();
    assert_eq!(entries.len(), 2);
    let expected = entries.iter().find(|(key, _)| key == name).map(|(_, entry)| *entry);
    assert_eq!(lookup(&trie, name), Some(expected));
    assert_eq!(expected.is_some(), name == b"a" || name == b"ab");
    kani::cover!(len == 2 && expected.is_some(), "weak export below a regular export");
    kani::cover!(len == 2 && query[0] == b'a' && expected.is_none(), "absent sibling of a real export");
}
