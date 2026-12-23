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
fn unplaced_symbol_cannot_contribute_a_function_or_boundary() {
    use super::symbol_offset;
    use bald_macho_types::{N_EXT, N_SECT, N_UNDF, Nlist64};
    use bald_macho_unwind_table::UnwindEntry;
    let (defined, live): (bool, bool) = kani::any();
    let (base, input, out, value, addend): (u64, u64, u64, u64, u64) = kani::any();
    let (length, encoding, lsda_off): (u32, u32, Option<u32>) = kani::any();
    let symbol = Nlist64 {
        n_strx: 1,
        n_type: N_EXT | if defined { N_SECT } else { N_UNDF },
        n_sect: u8::from(defined),
        n_desc: 0,
        n_value: value,
    };
    let mut looked_up = false;
    let offset = symbol_offset(&symbol, &addend.to_le_bytes(), 0, base, || {
        looked_up = true;
        live.then_some((out, input))
    });
    assert!(looked_up == defined);

    // Form the relocated address modulo 2^64 in wider arithmetic.
    let absolute =
        (u128::from(out) + u128::from(value) + u128::from(addend) + (1u128 << 64) - u128::from(input)) as u64;
    let addressable = defined && live && absolute >= base;
    assert!(offset.is_some() == addressable);
    let pair = offset
        .and_then(|address| UnwindEntry { func_off: address.try_into().ok()?, encoding, lsda_off }.with_end(length));
    let end = u128::from(absolute.wrapping_sub(base)) + u128::from(length);
    assert!(pair.is_some() == (addressable && end <= u128::from(u32::MAX)));
    if let Some([entry, boundary]) = pair {
        assert!(u64::from(entry.func_off) == absolute - base);
        assert!(entry.encoding == encoding && entry.lsda_off == lsda_off);
        assert!(u128::from(boundary.func_off) == end && boundary.encoding == 0 && boundary.lsda_off.is_none());
        kani::cover!(base == 0 && entry.func_off == 0 && length > 0, "placed at image offset zero");
        kani::cover!(base > 0 && boundary.func_off == u32::MAX, "last representable boundary");
    } else {
        kani::cover!(
            base == 0 && defined && !live && length > 0 && encoding != 0,
            "stripped named function at base zero"
        );
        kani::cover!(addressable && end > u128::from(u32::MAX), "boundary does not fit");
        kani::cover!(!defined && !looked_up, "import has no section");
    }
}
