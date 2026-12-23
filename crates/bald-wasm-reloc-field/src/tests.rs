use super::*;

const LONGEST: usize = 10;

fn written(kind: u8, value: u64) -> ([u8; LONGEST], usize) {
    let mut bytes = [0xaa; LONGEST];
    let width = RelocEncoding::for_kind(kind).width();
    store(kind, &mut bytes[..width], value).unwrap();
    (bytes, width)
}

#[test]
fn fields_hold_the_low_bits_at_their_full_width() {
    for (kind, value, expected) in [
        (0, 5, &[0x85, 0x80, 0x80, 0x80, 0][..]),
        (0, u64::MAX, &[0xff, 0xff, 0xff, 0xff, 0x0f]),
        (1, u64::MAX, &[0xff, 0xff, 0xff, 0xff, 0x7f]),
        (4, 1 << 31, &[0x80, 0x80, 0x80, 0x80, 0x78]),
        (5, 0x1_0203_0405, &[5, 4, 3, 2]),
        (16, 0x0102_0304_0506_0708, &[8, 7, 6, 5, 4, 3, 2, 1]),
        (14, u64::MAX, &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 1]),
        (15, u64::MAX, &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]),
    ] {
        let (bytes, width) = written(kind, value);
        assert_eq!(&bytes[..width], expected, "type {kind}");
    }
}

#[test]
fn a_field_refuses_the_wrong_width_and_lost_bits() {
    assert_eq!(write(0, &mut [0; 4], 0), Err("invalid relocation field width"));
    assert_eq!(write(0, &mut [0; 5], 1 << 32), Err("32-bit relocation overflow"));
    assert_eq!(write(14, &mut [0; 10], 1 << 32), Ok(()));
}

#[test]
fn ranges_follow_the_width_of_an_address() {
    let (narrow, wide) = (u64::from(u32::MAX), u64::MAX);
    assert_eq!(address(3, -1, narrow), None);
    assert_eq!(address(3, 1 << 32, narrow), None);
    assert_eq!(address(3, 1 << 32, wide), None);
    assert_eq!(address(14, 1 << 32, wide), Some(1 << 32));
    assert_eq!(address(4, -1, narrow), Some(u64::MAX));
    assert_eq!(address(4, -(1 << 31), wide), Some((-1i64 << 31) as u64));
    assert_eq!(address(4, -(1 << 31) - 1, wide), None);
    assert_eq!(address(5, -1, narrow), Some(u64::MAX));
    assert_eq!(address(5, -1, wide), None);
    assert_eq!(address(5, 1 << 32, wide), None);
    assert_eq!(address(15, -1, wide), Some(u64::MAX));
    assert_eq!(address(23, -(1 << 31), wide), Some((-1i64 << 31) as u64));
    assert_eq!(address(23, -(1 << 31) - 1, wide), None);
    assert_eq!(address(23, -(1 << 31) - 1, narrow), Some((-1i64 << 31) as u64 - 1));
    assert_eq!(address(27, -(1 << 40), wide), Some((-1i64 << 40) as u64));
    assert_eq!((slot(1, 3, 1), slot(12, 3, 1), slot(24, 0, 1)), (3, 2, u64::MAX));
}

#[test]
fn leb_fields_read_back() {
    for (kind, value, expected) in [
        (0, u64::from(u32::MAX), Number::Unsigned(u64::from(u32::MAX))),
        (0, 1 << 31, Number::Unsigned(1 << 31)),
        (6, 100, Number::Signed(100)),
        (4, 1 << 31, Number::Signed(-1 << 31)),
        (4, (1 << 31) - 1, Number::Signed((1 << 31) - 1)),
        (14, u64::MAX, Number::Unsigned(u64::MAX)),
        (15, 1 << 63, Number::Signed(i64::MIN)),
        (15, 1 << 62, Number::Signed(1 << 62)),
    ] {
        let (bytes, width) = written(kind, value);
        assert_eq!(read_leb(kind, &bytes[..width]), Some(expected), "type {kind}");
    }
}

#[test]
fn malformed_leb_fields_are_refused() {
    for (kind, bytes) in [
        (0, &[0x80, 0x80, 0x80, 0][..]),
        (0, &[0x80, 0x80, 0, 0x80, 0]),
        (0, &[0x80, 0x80, 0x80, 0x80, 0x80]),
        (0, &[0x80, 0x80, 0x80, 0x80, 0x10]),
        (4, &[0x80, 0x80, 0x80, 0x80, 0x08]),
        (4, &[0x80, 0x80, 0x80, 0x80, 0x70]),
        (5, &[0; 4]),
        (14, &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 2]),
        (15, &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 1]),
        (15, &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0, 0]),
    ] {
        assert_eq!(read_leb(kind, bytes), None, "type {kind} {bytes:?}");
    }
}
