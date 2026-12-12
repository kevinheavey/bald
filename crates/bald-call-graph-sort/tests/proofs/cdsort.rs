use super::Key;
#[kani::proof]
fn total_score_order() {
    let (a, b) = (f64::from_bits(kani::any()), f64::from_bits(kani::any()));
    let x: (u64, u64, usize) = kani::any();
    let y: (u64, u64, usize) = kani::any();
    let first = Key::new(a, x.0, x.1, x.2);
    let second = Key::new(b, y.0, y.1, y.2);
    assert_eq!(first.cmp(&second), (-a).total_cmp(&-b).then(x.cmp(&y)));
    kani::cover!(a.to_bits() == 0 && b.to_bits() == 1 << 63, "opposite signed zeros");
}
