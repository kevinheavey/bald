#[kani::proof]
#[kani::unwind(5)]
fn padding_matches_surviving_bytes() {
    let [a, b, c, d]: [u8; 4] = kani::any();
    kani::assume(a < b && b <= c && c < d && d <= 8);
    let ranges = [(u32::from(a), u32::from(b - a)), (u32::from(c), u32::from(d - c))];
    let live = |i: u8| !(a..b).contains(&i) && !(c..d).contains(&i);
    let mut count = 0u64;
    for i in 2..6 {
        count += u64::from(live(i));
    }
    let position = u64::from(kani::any::<u8>());
    let max = u64::from(kani::any::<u8>());
    let alignment = if kani::any() { 4 } else { 8 };
    let needed = (position.div_ceil(alignment) * alignment) - position;
    let keep = if max > 0 && max < needed { 0 } else { needed };
    let got = super::retained(position, alignment, max, count);
    assert_eq!(got, (keep <= count).then_some(keep));
    kani::cover!(got.is_none(), "insufficient padding");
    if let Some(n) = got {
        let mut mask = 0u32;
        super::trim_padding(2, 6, n, &ranges, &mut |(off, len)| {
            assert!(off >= 2 && len > 0 && off + len <= 6);
            let bits = ((1 << len) - 1) << off;
            assert_eq!(mask & bits, 0);
            mask |= bits;
        })
        .unwrap();
        let mut rank = 0;
        for i in 2..6 {
            assert_eq!(mask & (1 << i) != 0, live(i) && rank >= keep);
            rank += u64::from(live(i));
        }
        kani::cover!(a < 2 && b > 2 && c < 6 && d > 6 && needed > max && max > 0, "both edges clipped with max skip");
    }
}
