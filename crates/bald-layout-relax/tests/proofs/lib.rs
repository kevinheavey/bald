#[kani::proof]
#[kani::unwind(3)]
fn dense_halfword_keys() {
    let base = u64::MAX - 3;
    let mut labels = super::DenseRange::with_bounds(base / 2, base / 2 + 1, 2).unwrap();
    let a = 0;
    let b = if kani::any() { 0 } else { 2 };
    let remove = u64::from(kani::any::<u8>() & 3);
    let query = u64::from(kani::any::<u8>() & 3);
    assert!(super::insert_halfword(&mut labels, base + a, 1));
    assert_eq!(super::insert_halfword(&mut labels, base + b, 2), a != b);
    if let Some(key) = super::halfword(base + remove) {
        labels.remove(key);
    }
    let want = if remove == query {
        None
    } else if query == a {
        Some(1)
    } else if query == b {
        Some(2)
    } else {
        None
    };
    assert_eq!(super::halfword(base + query).and_then(|key| labels.get(key)).copied(), want);
    kani::cover!(a == b && query == a && remove == a + 1, "odd neighbor at upper edge");
}
