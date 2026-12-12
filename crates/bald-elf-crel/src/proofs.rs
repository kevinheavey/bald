use super::leb;

#[kani::proof]
#[kani::unwind(11)]
fn signed() {
    check::<true>();
}

#[kani::proof]
#[kani::unwind(11)]
fn unsigned() {
    check::<false>();
}

fn check<const SIGNED: bool>() {
    let bytes: [u8; 10] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 10);
    let mut pos = 0;
    let result = leb::<SIGNED>(&bytes[..len], &mut pos);
    // Build an exact mathematical value in 128 bits, including the sign of the last group.
    let mut value = 0i128;
    let mut consumed = 0;
    for b in bytes {
        if consumed == len {
            break;
        }
        value += i128::from(b & 127) << (7 * consumed);
        consumed += 1;
        if b < 128 {
            if SIGNED && b >= 64 {
                value -= 1i128 << (7 * consumed);
            }
            let fits = if SIGNED { i64::try_from(value).is_ok() } else { u64::try_from(value).is_ok() };
            assert!(result.ok() == fits.then_some(value as u64));
            assert!(pos == consumed);
            return;
        }
    }
    assert!(result.is_err() && pos == len);
}

// Two records with all three deltas present. The second has a continued
// offset. Negative symbol/type deltas can wrap and require wide storage.
#[kani::proof]
#[kani::unwind(3)]
fn accumulated_fields_maximum_and_fallback() {
    use super::{CompactRela, Malformed, Rela, decode_records};
    use std::mem::MaybeUninit;

    let scale = kani::any::<u8>() & 3;
    let first = kani::any::<u8>() & 15;
    let next = kani::any::<u16>() & 2047;
    let [s, t, a, u, v, b]: [u8; 6] = kani::any();
    kani::assume((s | t | a | u | v | b) < 128);
    let bytes = [20 | scale, first << 3 | 7, s, t, a, (next as u8) << 3 | 135, (next >> 4) as u8, u, v, b];
    let signed = |x: u8| i64::from((x << 1) as i8 >> 1);
    let symbol = signed(s) as u32;
    let kind = signed(t) as u32;
    let last_symbol = (signed(s) + signed(u)) as u32;
    let last_kind = (signed(t) + signed(v)) as u32;
    let expected = [
        (u64::from(first) << scale, symbol, kind, signed(a)),
        ((u64::from(first) + u64::from(next)) << scale, last_symbol, last_kind, signed(a) + signed(b)),
    ];
    let maximum = symbol.max(last_symbol);
    let mut full = [MaybeUninit::<Rela>::uninit(); 2];
    let mut compact = [MaybeUninit::<CompactRela>::uninit(); 2];
    // Enter the production loop just after the header, avoiding the
    // public wrappers' error formatting and allocation.
    let header = u64::from(bytes[0]);
    assert!(decode_records(&bytes, 1, header, &mut full, Ok).ok() == Some(maximum));
    let fits = maximum < 1 << 20 && kind.max(last_kind) < 1 << 12;
    let result =
        decode_records(&bytes, 1, header, &mut compact, |row| CompactRela::encode(row).ok_or(Malformed::WideRecord));
    if fits {
        assert!(result.ok() == Some(maximum));
    } else {
        assert!(matches!(result, Err(Malformed::WideRecord)));
    }
    for i in 0..2 {
        let fields = |r: Rela| (r.r_offset, r.sym(), r.rtype(), r.r_addend);
        // SAFETY: successful decoding initializes the entire destination.
        assert!(fields(unsafe { full[i].assume_init() }) == expected[i]);
        if fits {
            // SAFETY: all compact conversions succeeded.
            assert!(fields(unsafe { compact[i].assume_init() }.decode()) == expected[i]);
        }
    }
}
