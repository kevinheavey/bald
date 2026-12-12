#[kani::proof]
fn margin_covers_every_aligned_drift() {
    let bits = if kani::any() {
        16
    } else if kani::any() {
        21
    } else {
        28
    };
    let (from, to, addend): (u64, u64, i64) = kani::any();
    let delta = i128::from(to) + i128::from(addend) - i128::from(from);
    let margin = kani::any::<u64>() & !3;
    let m = i128::from(margin);
    let limit = 1i128 << (bits - 1);
    let ok = super::fits_margin(delta, bits, margin);
    assert_eq!(ok, delta % 4 == 0 && delta - m >= -limit && delta + m < limit);
    let drift = i128::from(kani::any::<i64>()) & !3;
    if ok && (-m..=m).contains(&drift) {
        assert!((-limit..limit).contains(&(delta + drift)) && (delta + drift) % 4 == 0);
    }
    kani::cover!(ok && m > 0 && delta - m == -limit, "lower reach endpoint");
    kani::cover!(!ok && m == limit && delta == 0, "no reach left");
}
