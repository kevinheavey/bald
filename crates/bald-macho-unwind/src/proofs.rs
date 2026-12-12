#[kani::proof]
fn encoded_pointer_width_and_application() {
    let (value, base, enc): (u64, u64, u8) = kani::any();
    let mut bytes = [0u8; 9];
    bytes[1..].copy_from_slice(&value.to_le_bytes());
    let n = usize::from(kani::any::<u8>() % 10);
    let application = (enc >> 4) & 7;
    let raw = match enc & 15 {
        0 | 4 | 12 => Some((8, value)),
        2 => Some((2, value & 65535)),
        3 => Some((4, value & 0xffff_ffff)),
        10 => Some((2, ((value << 48) as i64 >> 48) as u64)),
        11 => Some((4, ((value << 32) as i64 >> 32) as u64)),
        _ => None,
    };
    assert_eq!(super::encoded_size(enc), raw.map(|r| r.0));
    let expected = raw.and_then(|(w, x)| {
        if n <= w {
            None
        } else {
            match application {
                0 => Some(x),
                1 => Some((u128::from(base) + 1 + u128::from(x)) as u64),
                _ => None,
            }
        }
    });
    assert_eq!(super::read_encoded(&bytes[..n], 1, enc, base), expected);
    kani::cover!(enc == 0x1a && expected == Some(0) && base != 0, "negative relative pointer");
}
#[kani::proof]
fn layout_partitions_and_sentinel() {
    let [n, l, p]: [usize; 3] = kani::any();
    // Unique mathematical quotient for entry_count.div_ceil(PAGE_ENTRIES).
    // Describe its exact range without bit-blasting a 64-bit division.
    assert_eq!(super::PAGE_ENTRIES, 511);
    let count: usize = kani::any();
    let pages = count as u128;
    let capacity = pages * 511;
    kani::assume(capacity >= n as u128 && capacity < n as u128 + 511);
    let got = super::UnwindLayout::checked(n, l, p, count);
    let index = 28 + 4 * p as u128;
    let lsda = index + 12 * (pages + 1);
    let start = lsda + 8 * l as u128;
    let end = start + 8 * (pages + n as u128);
    assert_eq!(got.is_ok(), n == 0 || (l <= n && end <= u128::from(u32::MAX)));
    if let Ok(plan) = got {
        if n == 0 {
            assert_eq!(plan.total, 0);
            assert_eq!(plan.index_count, 0);
            return;
        }
        assert_eq!((plan.common_off, plan.pers_off), (28, 28));
        assert_eq!(plan.pers_count as usize, p);
        assert_eq!(plan.index_off as u128, index);
        assert_eq!(plan.index_count as u128, pages + 1);
        assert_eq!(plan.lsda_index_off_usize as u128, lsda);
        assert_eq!(plan.pages_off as u128, start);
        assert_eq!(plan.pages_off_u32 as u128, start);
        assert_eq!(plan.total as u128, end);
        if (510..=512).contains(&n) {
            assert_eq!(plan.index_count, if n <= 511 { 2 } else { 3 });
        }
        kani::cover!(n == 510, "below boundary");
        kani::cover!(n == 511, "full page");
        kani::cover!(n == 512, "two pages");
    }
}
