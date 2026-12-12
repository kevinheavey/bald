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

// Each child occupies a separate slot. A parent may use the one- or two-byte
// ULEB spelling of the slot address. Either sibling order is legal. Corrupt
// offsets refer to EOF, so merely visiting the parent is still well-defined.
#[kani::proof]
#[kani::unwind(4)]
fn terminal_prefix_lookup_follows_only_the_requested_offsets() {
    use super::{ExportKind, Terminal};

    let wide: [bool; 3] = kani::any();
    let bad: [bool; 3] = kani::any();
    let swap: bool = kani::any();
    let weak = Terminal::new(ExportKind::Regular, true, 2);
    let absolute = Terminal::new(ExportKind::Absolute, false, 3);
    let prefix = Terminal::new(ExportKind::Regular, false, 1);
    let mut trie = [0, 1, b'a', 0, 0, 0, 2, 0, 1, 2, b'b', 0, 0, 0, 0, 0, 0, 0, 2, 4, 2, 0, 2, 2, 3, 0];
    let edge = |i: usize, at: u8| (if bad[i] { 26 } else { at }) | (u8::from(wide[i]) << 7);
    trie[4] = edge(0, 6);
    trie[12] = edge(1, if swap { 22 } else { 18 });
    let next = 13 + usize::from(wide[1]);
    trie[next] = b'c';
    trie[next + 2] = edge(2, if swap { 18 } else { 22 });

    // Enumerate the three bindings directly, independently of the wire format.
    let bytes: [u8; 2] = kani::any();
    let n = kani::any_where(|n: &usize| *n <= 2);
    let query = &bytes[..n];
    let expected = if n == 0 || bytes[0] != b'a' {
        Some(None)
    } else if bad[0] {
        None
    } else if n == 1 {
        Some(Some(prefix))
    } else {
        match bytes[1] {
            b'b' => (!bad[1]).then_some(Some(if swap { absolute } else { weak })),
            b'c' => (!bad[2]).then_some(Some(if swap { weak } else { absolute })),
            _ => Some(None),
        }
    };
    let result = lookup(&trie, query);
    assert!(result == expected);
    kani::cover!(
        query == b"a" && bad[1] && bad[2] && result == Some(Some(prefix)),
        "terminal with two broken children"
    );
    kani::cover!(query == b"ac" && bad[1] && wide == [true; 3] && result == Some(Some(weak)), "skip bad first child");
    kani::cover!(query == b"ab" && !bad[0] && bad[1] && result.is_none(), "follow bad first child");
    kani::cover!(query == b"ac" && !bad[0] && bad[2] && result.is_none(), "follow bad second child");
    kani::cover!(query == b"ab" && bad[0] && result.is_none(), "broken root offset");
    kani::cover!(query == b"ad" && result == Some(None), "absent sibling");
}
