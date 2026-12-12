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
    let mut appended = (9, 0);
    let mut tail = Vec::with_capacity(4);
    let known = |s: &[u8]| (s == b"x").then_some(3);
    let got = super::locate(&input, at, &mut tail, &mut appended, known);
    let mut end = at;
    while end < 3 && input[end] != 0 {
        end += 1;
    }
    if end == 3 {
        assert!(got.is_none() && tail.is_empty() && appended.1 == 0);
        return;
    }
    let key = &input[at..end];
    let old = key == b"x";
    let addr = if old { 3 } else { 9 };
    let (offset, new) = got.unwrap();
    assert_eq!(offset, addr);
    assert_eq!(new, (!old).then_some(key));
    let lookup = |s: &[u8]| known(s).or_else(|| (Some(s) == new).then_some(offset));
    assert_eq!(super::locate(&input, at, &mut tail, &mut appended, lookup), Some((addr, None)));
    assert!(super::locate(b"bad", 0, &mut tail, &mut appended, lookup).is_none());
    assert_eq!(tail.as_slice(), if old { &[][..] } else { &input[at..=end] });
    assert_eq!(appended.1, tail.len() as u64);
    kani::cover!(old && at == 1, "known suffix");
    kani::cover!(key.is_empty(), "empty string");
}
