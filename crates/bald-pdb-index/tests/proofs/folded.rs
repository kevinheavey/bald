// Scalar lexicographic order, independent of word boundaries and lane arithmetic.
fn folded_order(a: &[u8], b: &[u8]) -> std::cmp::Ordering {
    for i in 0..a.len().min(b.len()) {
        let x = a[i].to_ascii_lowercase();
        let y = b[i].to_ascii_lowercase();
        if x != y {
            return x.cmp(&y);
        }
    }
    a.len().cmp(&b.len())
}

// The helper compares words in pairs, so unequal tails are meaningful
// here only for equal word counts. The caller handles all length differences.
#[kani::proof]
#[kani::unwind(16)]
fn folded_tails_follow_the_first_word() {
    let a: [u8; 15] = kani::any();
    let b: [u8; 15] = kani::any();
    let a = &a[..8 + usize::from(kani::any::<u8>() & 7)];
    let b = &b[..8 + usize::from(kani::any::<u8>() & 7)];
    let actual = super::compare_folded(a, b);
    assert!(actual == folded_order(a, b));
    kani::cover!(a.len() == 8 && b.len() == 15 && a == &b[..8] && actual.is_lt(), "one empty tail");
    kani::cover!(
        a.len() == 15 && b.len() == 14 && a[..8] == b[..8] && a[8] == b'Z' && b[8] == b'a' && actual.is_gt(),
        "folding reverses raw tail order"
    );
    kani::cover!(a.len() == 15 && b.len() == 15 && a[14] != b[14] && actual.is_eq(), "last folded byte ties");
}

// compare peels one byte before its word loop. Lengths 16 and 17
// therefore straddle the boundary between one word and two.
#[kani::proof]
#[kani::unwind(24)]
fn long_names_compare_length_before_folded_bytes() {
    let a: [u8; 23] = kani::any();
    let b: [u8; 23] = kani::any();
    let a = &a[..16 + usize::from(kani::any::<u8>() & 7)];
    let b = &b[..16 + usize::from(kani::any::<u8>() & 7)];
    let expected = if a.len() == b.len() { folded_order(a, b) } else { a.len().cmp(&b.len()) };
    let actual = super::compare(a, b, true);
    assert!(actual == expected);
    kani::cover!(a.len() == 16 && b.len() == 17 && a[0] == b'z' && b[0] == b'a' && actual.is_lt(), "shorter wins");
    kani::cover!(a.len() == 17 && b.len() == 16 && a[0] == b'a' && b[0] == b'z' && actual.is_gt(), "longer loses");
    kani::cover!(
        a.len() == 23 && b.len() == 23 && a[..22] == b[..22] && a[22] == b'Z' && b[22] == b'a' && actual.is_gt(),
        "folded last byte after two shared words"
    );
    kani::cover!(a.len() == 17 && b.len() == 17 && a[16] != b[16] && actual.is_eq(), "case tie at exact word boundary");
}
