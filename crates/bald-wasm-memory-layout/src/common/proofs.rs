#[kani::proof]
#[kani::unwind(4)]
fn independent_maxima_and_aligned_ranges() {
    let [a, b, c] = kani::any::<[u8; 3]>().map(|v| u32::from(v % 32));
    let [x, y, z] = kani::any::<[u32; 3]>().map(u64::from);
    let mut first = (u64::from(a), x);
    super::Allocation(&mut first).include(super::AlignmentPower(b), y);
    assert_eq!(first, (u64::from(a.max(b)), x.max(y)));
    let mut entries = [first, (u64::from(c), z)];
    if kani::any() {
        entries.swap(0, 1);
    }
    let mut end: u64 = kani::any();
    let original = entries;
    let mut cursor = u128::from(end);
    let got = super::place_allocations(entries.iter_mut(), &mut end);
    for i in 0..2 {
        let (power, size) = original[i];
        let mask = (1u128 << power) - 1;
        let gap = (0u128.wrapping_sub(cursor)) & mask;
        cursor += gap;
        if got.is_ok() {
            assert_eq!(u128::from(entries[i].0), cursor);
            assert_eq!(entries[i].1, size);
            assert_eq!(cursor & mask, 0);
        }
        cursor += u128::from(size);
    }
    assert_eq!(got.is_ok(), cursor <= u128::from(u64::MAX));
    if got.is_ok() {
        assert_eq!(u128::from(end), cursor);
    }
    kani::cover!(a > b && y > x && got.is_ok(), "competing declarations");
    kani::cover!(got.is_err(), "cursor overflow");
}
