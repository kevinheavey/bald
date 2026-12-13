//! Classify the output at a previously verified whole-string copy.
//! The caller supplies its identity and checks the live section elsewhere.

#[derive(Debug, PartialEq, Eq)]
pub enum Span {
    CheckLive,
    Inactive(usize),
    Corrupt,
}

/// A complete live prefix takes precedence. Only a strictly shorter
/// whole previous section may be consumed as inactive. Never advance on
/// a partial match or a zero-length witness.
pub fn classify(old: &[u8], current: &[u8], bytes: &[u8]) -> Span {
    if old.is_empty() || current.len() <= old.len() || bytes.starts_with(current) {
        Span::CheckLive
    } else if bytes.starts_with(old) {
        Span::Inactive(old.len())
    } else {
        Span::Corrupt
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(8)]
fn inactive_prefix_is_exclusive_complete_and_nonempty() {
    // All byte values, lengths 0..=4, 0..=6 and 0..=8. Compare
    // independently by index, including truncated output slices.
    let (a, b, c): ([u8; 4], [u8; 6], [u8; 8]) = kani::any();
    let (m, n, p): (usize, usize, usize) = kani::any();
    kani::assume(m <= 4 && n <= 6 && p <= 8);
    let result = classify(&a[..m], &b[..n], &c[..p]);
    let intact = (0..m).all(|i| i < p && a[i] == c[i]);
    let live = (0..n).all(|i| i < p && b[i] == c[i]);
    assert_eq!(result == Span::CheckLive, m == 0 || n <= m || live);
    assert_eq!(result == Span::Corrupt, m > 0 && n > m && !live && !intact);
    if let Span::Inactive(length) = result {
        assert!(length == m && 0 < length && length <= p && intact && !live);
    }
    kani::cover!(result == Span::Inactive(4) && p == 4, "exactly one old section");
    kani::cover!(result == Span::Corrupt && m == 4 && p == 3 && a[..3] == c[..3], "missing last byte");
    kani::cover!(m == 4 && n == 6 && intact && live, "live data extends the same prefix");
}

#[test]
fn an_old_copy_cannot_swallow_the_identical_start_of_a_longer_live_section() {
    let old = b"a\0";
    let live = b"a\0b\0";
    assert_eq!(classify(old, live, b"a\0b\0c\0"), Span::CheckLive);
    assert_eq!(classify(old, live, b"a\0c\0"), Span::Inactive(2));
    assert_eq!(classify(old, live, b"a"), Span::Corrupt);
    assert_eq!(classify(old, live, b"x\0"), Span::Corrupt);
    assert_eq!(classify(live, old, live), Span::CheckLive);
    assert_eq!(classify(b"", live, b""), Span::CheckLive);
}
