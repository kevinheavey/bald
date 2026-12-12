use super::{Leb128Error, read_sleb128, read_uleb128, read_uleb128_2_or_3};
use Leb128Error::{Overflow, TooLong, Truncated};

// Interpret the prefix as base-128 digits, then subtract the modulus
// for a negative number. Even all ten digits fit in the wide accumulator.
fn reference(bytes: &[u8], signed: bool) -> (Result<i128, Leb128Error>, usize) {
    let mut value = 0i128;
    let mut place = 1i128;
    for (i, &digit) in bytes.iter().take(10).enumerate() {
        value += i128::from(digit % 128) * place;
        place *= 128;
        if digit < 128 || i == 9 {
            if signed && digit & 64 != 0 {
                value -= place;
            }
            let fits = if signed { i64::try_from(value).is_ok() } else { u64::try_from(value).is_ok() };
            return (
                if !fits {
                    Err(Overflow)
                } else if digit >= 128 {
                    Err(TooLong)
                } else {
                    Ok(value)
                },
                i + 1,
            );
        }
    }
    (Err(Truncated), bytes.len())
}

#[kani::proof]
#[kani::unwind(12)]
fn wide_digits_determine_value_error_and_consumption() {
    let input: [u8; 12] = kani::any();
    let len = kani::any_where(|n: &usize| (1..=12).contains(n));
    let bytes = &input[..len];
    let mut u = 1;
    let mut s = 1;
    let unsigned = read_uleb128(bytes, &mut u).map(i128::from);
    let signed = read_sleb128(bytes, &mut s).map(i128::from);
    assert_eq!((unsigned, u - 1), reference(&bytes[1..], false));
    assert_eq!((signed, s - 1), reference(&bytes[1..], true));
    kani::cover!(u == 2 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 1");
    kani::cover!(u == 3 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 2");
    kani::cover!(u == 4 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 3");
    kani::cover!(u == 5 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 4");
    kani::cover!(u == 6 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 5");
    kani::cover!(u == 7 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 6");
    kani::cover!(u == 8 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 7");
    kani::cover!(u == 9 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 8");
    kani::cover!(u == 10 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 9");
    kani::cover!(u == 11 && unsigned.is_ok() && signed.is_ok(), "terminator at byte 10");
    kani::cover!(signed == Ok(i128::from(i64::MIN)), "signed minimum");
    kani::cover!(unsigned == Ok(i128::from(u64::MAX)), "unsigned maximum");
    kani::cover!(s == 11 && signed == Ok(-1), "padded negative");
    kani::cover!(u == 11 && unsigned == Ok(0), "padded zero");
    kani::cover!(s == 10 && signed == Err(Truncated), "missing tenth byte");
    kani::cover!(signed == Err(Overflow) && unsigned.is_ok(), "unsigned only");
    kani::cover!(unsigned == Err(Overflow) && signed.is_ok(), "signed only");
    kani::cover!(unsigned == Err(TooLong) && signed == Err(TooLong) && len == 12, "ignore eleventh byte");
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
    fallback: bool,
}

#[kani::proof]
#[kani::unwind(5)]
fn short_reader_preserves_the_fallback_cursor() {
    let input: [u8; 5] = kani::any();
    let len = kani::any_where(|n: &usize| (2..=5).contains(n));
    kani::assume(input[1] >= 128);
    let mut r = Reader { bytes: &input[..len], pos: 1, fallback: false };
    let result = read_uleb128_2_or_3(
        &mut r,
        |r| (r.bytes, &mut r.pos),
        |r| {
            assert_eq!(r.pos, 1);
            r.fallback = true;
            Err(())
        },
    );
    let (value, used) = reference(&input[1..len], false);
    let fast = used <= 3 && value.is_ok();
    assert_eq!(r.fallback, !fast);
    assert_eq!(r.pos, if fast { 1 + used } else { 1 });
    assert_eq!(result.map(i128::from), if fast { Ok(value.unwrap()) } else { Err(()) });
    kani::cover!(fast && used == 2, "two bytes");
    kani::cover!(fast && used == 3, "three bytes");
    kani::cover!(r.fallback && value.is_ok(), "longer");
    kani::cover!(r.fallback && value.is_err(), "truncated");
}
