#[kani::proof]
fn aligned_tail_translation() {
    let prefix = u64::from(kani::any::<u32>());
    let alignment = 1u64 << (kani::any::<u8>() % 32);
    let start = prefix.next_multiple_of(alignment);
    let reserve = u64::from(kani::any::<u32>()) * 4096;
    let end = start + reserve;
    let shift = super::tail_shift(prefix, end, alignment);
    assert!(prefix + shift >= end && prefix + shift - end < alignment);
    assert_eq!(shift % alignment, 0);
    let probe = u64::from(kani::any::<u32>());
    let mut moved = probe;
    super::shift_offset(&mut moved, prefix, shift);
    if probe < prefix {
        assert_eq!(moved, probe);
    } else {
        assert_eq!(moved - (prefix + shift), probe - prefix);
        assert_eq!(moved % alignment, probe % alignment);
    }
    kani::cover!(probe == prefix && reserve > 0 && prefix % alignment != 0, "unaligned first virtual byte");
}
