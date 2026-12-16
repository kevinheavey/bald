#![forbid(unsafe_code)]
use bald_validate_elf::Rela;
use bald_validate_got::{Error, fields::check};
const ABS64: u32 = 1;
const PC32: u32 = 2;
const PLT32: u32 = 4;
const PC64: u32 = 24;
const ABS32: u32 = 10;
const ABS32S: u32 = 11;
const TPOFF64: u32 = 18;
const TPOFF32: u32 = 23;
const DTPOFF32: u32 = 21;

fn row(offset: u64, kind: u32, symbol: usize, addend: i64) -> Rela {
    Rela { section: 1, offset, kind, symbol, addend }
}

#[test]
fn adjacent_fields_and_copied_bytes_are_all_checked() {
    let rows = [row(1, PLT32, 1, -4), row(5, ABS64, 2, 3), row(14, PC64, 2, -1)];
    let mut original = [0x90; 23];
    original[0] = 0xe8;
    let mut actual = original;
    actual[1..5].copy_from_slice(&(-5i32).to_le_bytes());
    actual[5..13].copy_from_slice(&0x2003u64.to_le_bytes());
    actual[14..22].copy_from_slice(&0xff1u64.to_le_bytes());
    let test = |image: &[u8], fields: &[Rela]| {
        check::<Error>(&original, image, 0x1000, fields, &mut Default::default(), |r| Ok(r.symbol as u64 * 0x1000))
    };
    assert!(matches!(test(&actual, &rows), Ok(3)));
    for i in 0..actual.len() {
        actual[i] ^= 1;
        assert!(matches!(test(&actual, &rows), Err(Error::Contradiction(_))));
        actual[i] ^= 1;
    }
    assert!(matches!(test(&actual, &rows[..2]), Err(Error::Contradiction(_))));
    for bad in [row(1, PLT32, 1, -4), row(4, PC32, 1, 0), row(u64::MAX, PC64, 1, 0), row(5, 0xff, 1, 0)] {
        assert!(matches!(test(&actual, &[rows[0], bad]), Err(Error::Unsupported(_))));
    }
}

#[test]
fn field_boundaries_with_extreme_addends() {
    let min = i128::from(i32::MIN);
    let max = i128::from(i32::MAX);
    let unsigned = i128::from(u32::MAX);
    for kind in [ABS32, ABS32S, PC32, PLT32, DTPOFF32, TPOFF32, ABS64, PC64, TPOFF64] {
        let full = matches!(kind, ABS64 | PC64 | TPOFF64);
        let width = if full { 8 } else { 4 };
        for place in [0, u64::MAX - 8] {
            let p = if matches!(kind, PC32 | PLT32 | PC64) { i128::from(place) } else { 0 };
            for addend in [i64::MIN, -4, 0, i64::MAX] {
                let rows = [row(0, kind, 1, addend)];
                for value in [min - 1, min, -1, 0, max, max + 1, unsigned, unsigned + 1] {
                    let symbol = (value + p - i128::from(addend)) as u64;
                    let bytes = (value as u64).to_le_bytes();
                    let check_target = |address| {
                        check::<Error>(&[0; 8][..width], &bytes[..width], place, &rows, &mut Default::default(), |_| {
                            Ok(address)
                        })
                    };
                    let fits = full
                        || if kind == ABS32 { (0..=unsigned).contains(&value) } else { (min..=max).contains(&value) };
                    if fits {
                        assert_eq!(check_target(symbol), Ok(1));
                        assert!(matches!(check_target(symbol ^ (1 << 63)), Err(Error::Contradiction(_))));
                    } else {
                        assert!(matches!(check_target(symbol), Err(Error::Contradiction(_))));
                    }
                }
            }
        }
    }
}
