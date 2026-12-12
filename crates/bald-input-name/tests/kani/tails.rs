// Include unaligned subslices and the caller's empty-name bypass. In
// particular, prefix and padding bytes can contain arbitrary nonzero data.
#[kani::proof]
#[kani::unwind(8)]
fn partial_words_equal_the_zero_padded_suffix() {
    let data: [u8; 17] = kani::any();
    let skip = usize::from(kani::any::<bool>());
    let len = kani::any_where(|n: &usize| *n <= 16);
    let bytes = &data[skip..skip + len];
    let n = kani::any_where(|m: &usize| *m < 8 && *m <= len);
    let start = len - n;
    if n == 0 {
        assert!(name_route_hash(&bytes[start..]) == name_hash_finish(0, 0));
        kani::cover!(len == 8, "no partial word after the full word");
        return;
    }
    let mut expected = 0;
    for i in 0..n {
        expected |= u64::from(bytes[start + i]) << (8 * i);
    }
    assert!(load_partial_word(bytes, start) == expected);
    kani::cover!(len == 7 && n == 7, "short overlapping loads");
    kani::cover!(len == 8 && n == 1 && skip != 0, "unaligned last word");
    kani::cover!(len == 15 && n == 7, "tail after a complete word");
}
