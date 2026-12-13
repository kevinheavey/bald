// The cache can store a compressed frame as a mix of literals and input
// references. Two source runs can overlap or appear out of source order.
#[kani::proof]
#[kani::unwind(4)]
fn references_and_literals_restore_exact_bytes() {
    let source: [u8; 4] = kani::any();
    let (a, b, literal): (u8, u8, u8) = kani::any();
    let record = [
        1, 5, 0, 0, 0, // version and output length
        1, a, 0, 0, 0, 2, 0, 0, 0, // two referenced bytes
        0, 1, 0, 0, 0, literal, // a literal byte
        1, b, 0, 0, 0, 2, 0, 0, 0,
    ];
    let len: usize = kani::any();
    kani::assume(len <= record.len());
    let decoded = super::store::unpack(&source, &record[..len], 1);
    let valid = len == record.len() && a <= 2 && b <= 2;
    assert!(decoded.is_some() == valid);
    if let Some(bytes) = decoded {
        let (a, b) = (a as usize, b as usize);
        assert!(bytes.len() == 5);
        assert!(bytes[0] == source[a] && bytes[1] == source[a + 1]);
        assert!(bytes[2] == literal);
        assert!(bytes[3] == source[b] && bytes[4] == source[b + 1]);
    }
    kani::cover!(valid && a == 2 && b == 0, "reverse source order");
    kani::cover!(valid && a == b, "repeated run");
    kani::cover!(len + 1 == record.len() && a == 0 && b == 0, "last length truncated");
    kani::cover!(len == record.len() && a == 0 && b == 3, "second run crosses source end");
}

// Start from any reduced Adler-32 state, including near either modulus.
// Combining any single byte must match the RFC 1950 recurrence.
#[kani::proof]
fn combine_matches_one_adler_step() {
    let (a, b, byte): (u16, u16, u8) = kani::any();
    kani::assume(a < 65521 && b < 65521);
    let (a, b, x) = (u32::from(a), u32::from(b), u32::from(byte));
    let prefix = a | b << 16;
    let suffix = (1 + x) * 65537;
    let combined = super::adler32_combine(prefix, suffix, 1);
    let reduce = |v: u32| if v >= 65521 { v - 65521 } else { v };
    let low = reduce(a + x);
    let high = reduce(b + low);
    assert!(combined == (low | high << 16));
    kani::cover!(a + x >= 65521, "low word wraps");
    kani::cover!(b + low >= 65521, "high word wraps");
    kani::cover!(prefix == 1 && combined == suffix, "empty prefix");
}
