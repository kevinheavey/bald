use super::OrderedRadix;
#[kani::proof]
#[kani::unwind(3)]
fn wide_and_compact_track_predecessor() {
    let a = u32::from(kani::any::<u8>());
    let b = 64 + u32::from(kani::any::<u8>() & 63);
    kani::assume(a > 0 && a < b);
    let build = |compact| {
        let mut map = OrderedRadix::new(compact, 3);
        map.push(0, 0);
        map.push(1, a);
        map.push(2, b);
        map.complete(2, b);
        map
    };
    let wide = build(false);
    let compact = build(true);
    assert_eq!(wide.wide.len(), 2);
    assert_eq!(compact.fine.len(), 2);
    for i in 0..2 {
        let floor = (i * 64) as u32;
        let expected = u32::from(a <= floor) + u32::from(b <= floor);
        assert_eq!(wide.wide[i], expected);
        assert_eq!(compact.coarse[0] + u32::from(compact.fine[i]), expected);
    }
    kani::cover!(a == 64, "middle starts at boundary");
    kani::cover!(b == 64, "last starts at boundary");
    kani::cover!(a > 64, "initial fragment crosses buckets");
}
#[kani::proof]
#[kani::unwind(3)]
fn block_rollover_resets_delta() {
    let mut map = OrderedRadix::new(true, 2);
    map.next_bucket = 255;
    let base = u32::from(kani::any::<u16>());
    map.base = base;
    let last = base + u32::from(kani::any::<u16>() % 16321);
    map.assign(last);
    map.assign(last + 1);
    assert_eq!(base + u32::from(map.fine[0]), last);
    assert_eq!(map.coarse[0], last + 1);
    assert_eq!(map.fine[1], 0);
}
