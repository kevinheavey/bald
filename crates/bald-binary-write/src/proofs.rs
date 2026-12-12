#[kani::proof]
#[kani::unwind(11)]
fn relocated_uleb_fits_exactly() {
    let mut dest = [0x55; 12];
    let x: u64 = kani::any();
    let n = kani::any_where(|n: &usize| *n <= 10);
    let fits = super::write_uleb128_fixed(&mut dest[1..1 + n], x);
    let limit = 1u128 << (7 * n);
    let mut got = 0u128;
    for i in 0..n {
        let b = dest[i + 1];
        assert_eq!(b >= 128, i + 1 < n);
        got |= u128::from(b & 127) << (7 * i);
    }
    assert_eq!(fits, u128::from(x) < limit);
    assert_eq!(got, u128::from(x) & (limit - 1));
    assert_eq!((dest[0], dest[n + 1]), (0x55, 0x55));
    kani::cover!(!fits && n == 9, "last bit discarded");
}

#[kani::proof]
#[kani::unwind(11)]
fn signed_encoding_is_shortest() {
    let v: i64 = kani::any();
    let mut bytes = super::Vec::with_capacity(10);
    super::write_sleb128(&mut bytes, v);
    let n = bytes.len();
    assert!((1..=10).contains(&n));
    let mut got = 0i128;
    for i in 0..n {
        let b = bytes[i];
        assert_eq!(b >= 128, i + 1 < n);
        got |= i128::from(b & 127) << (7 * i);
    }
    if bytes[n - 1] & 64 != 0 {
        got -= 1i128 << (7 * n);
    }
    assert_eq!(got, i128::from(v));
    if n > 1 {
        let bound = 1i128 << (7 * (n - 1) - 1);
        assert!(got < -bound || got >= bound);
    }
    kani::cover!(v == i64::MIN, "last signed group");
}
