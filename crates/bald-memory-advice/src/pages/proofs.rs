#[cfg(target_os = "linux")]
#[kani::proof]
#[kani::unwind(3)]
fn chunks_cover_exactly_the_accepted_pages() {
    const PAGE: usize = 1 << 22;
    let [a, b, c, d] = kani::any::<[usize; 4]>();
    kani::assume(a <= b);
    kani::assume(a < 8 && b < 8 && c <= 8 && d <= 8);
    let ranges = [(a * PAGE, c * PAGE), (b * PAGE, (d * PAGE).saturating_sub(1))];
    let mut merged = Vec::with_capacity(2);
    for range in ranges {
        super::merge_page_range(&mut merged, range, std::num::NonZeroUsize::new(PAGE).unwrap());
    }
    let mut chunks = 0;
    let x = usize::from(kani::any::<u8>());
    let mut hits = 0;
    let mut end = 0;
    for &range in &merged {
        for (start, len) in super::discard_chunks(range) {
            chunks += 1;
            assert!(start >= end && start % PAGE == 0 && len % PAGE == 0 && len > 0 && len <= 32 << 20);
            end = start + len;
            hits += i32::from(start / PAGE <= x && x < end / PAGE);
        }
    }
    assert_eq!(hits, i32::from((a..a + c).contains(&x) || (b..b + d).contains(&x)));
    kani::cover!(chunks == 2 && a == 0 && b == 7 && c == 8 && d > 1, "coalesced range split across 32 MiB");
}
#[cfg(target_os = "linux")]
#[kani::proof]
#[kani::unwind(3)]
fn discard_ignores_overflow_and_misalignment() {
    let len: usize = kani::any();
    kani::assume(len > 0);
    let chunks = super::input_discard_chunks(vec![(1, len), (usize::MAX - 4095, len)], 4096);
    assert!(chunks.is_empty());
    kani::cover!(len == usize::MAX, "rounding itself overflows");
}
