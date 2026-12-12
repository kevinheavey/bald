use std::mem::MaybeUninit;
#[kani::proof]
#[kani::unwind(4)]
fn disjoint_blocks_match_serial_offsets() {
    // The parser supplies exact sizes. Vary both the index hint and
    // the byte hint independently of the serial record lengths.
    let len = if kani::any() { 4 } else { 8 };
    let boundary = if kani::any() { 4 } else { 8 };
    let count = if kani::any() { 1 } else { 2 };
    let mut slots = [MaybeUninit::uninit(); 3];
    let (a, b) = slots.split_at_mut(count);
    let ok = super::fill_lengths(0, boundary, a, [Some(len)].into_iter()).is_some()
        && super::fill_lengths(boundary, len + 12, b, [Some(8), Some(4)].into_iter()).is_some();
    assert_eq!(ok, boundary == len && count == 1);
    if ok {
        // SAFETY: same condition as the caller's set_len. Kani also checks
        // for uninitialized reads when exposing the three result slots.
        let offsets = slots.map(|s| unsafe { s.assume_init() });
        assert_eq!((offsets[0], offsets[1], offsets[2]), (56, 56 + len as u32, 64 + len as u32));
    }
    kani::cover!(!ok, "index disagrees with byte split");
}
