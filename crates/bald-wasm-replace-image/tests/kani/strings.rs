#[allow(dead_code, reason = "Kani's scalar replacement for SIMD byte search")]
fn find(bytes: &[u8]) -> Option<usize> {
    bytes.iter().position(|&x| x == 0)
}
#[kani::proof]
#[kani::stub(super::find_zero, find)]
#[kani::unwind(5)]
fn place_once_or_leave_tail_unchanged() {
    let input: [u8; 3] = kani::any();
    let at = usize::from(kani::any::<bool>());
    let mut tail = super::Tail { start: 9, bytes: Vec::with_capacity(4) };
    let known = |s: &[u8]| (s == b"x").then_some(3);
    let got = tail.locate(&input, at, known);
    let mut end = at;
    while end < 3 && input[end] != 0 {
        end += 1;
    }
    if end == 3 {
        assert!(got.is_none() && tail.bytes.is_empty());
        return;
    }
    let key = &input[at..end];
    let old = key == b"x";
    let addr = if old { 3 } else { 9 };
    let (offset, new) = got.unwrap();
    assert_eq!(offset, addr);
    assert_eq!(new, (!old).then_some(key));
    let lookup = |s: &[u8]| known(s).or_else(|| (Some(s) == new).then_some(offset));
    assert_eq!(tail.locate(&input, at, lookup), Some((addr, None)));
    assert!(tail.locate(b"bad", 0, lookup).is_none());
    assert_eq!(tail.bytes.as_slice(), if old { &[][..] } else { &input[at..=end] });
    assert_eq!(tail.start, 9);
    kani::cover!(old && at == 1, "known suffix");
    kani::cover!(key.is_empty(), "empty string");
}
