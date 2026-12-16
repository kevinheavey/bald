use bald_wasm_binary::binary::Reader;

#[test]
fn wasm_width_limit_and_fifth_byte_sign_bits() {
    for last in 0..=255u8 {
        let bytes = [0x80, 0x80, 0x80, 0x80, last];
        assert_eq!(Reader::new(&bytes).u32().is_ok(), last < 16);
        assert_eq!(Reader::new(&bytes).i32().is_ok(), last < 8 || (120..128).contains(&last));
    }
    // A padded zero/-1 can fit the shared 64-bit codec while exceeding
    // Wasm's five-byte field limit. Leave the sixth byte unconsumed.
    for (bytes, signed) in [([0x80, 0x80, 0x80, 0x80, 0x80, 0], false), ([0xff, 0xff, 0xff, 0xff, 0xff, 0x7f], true)] {
        let mut reader = Reader::new(&bytes);
        assert!(if signed { reader.i32().is_err() } else { reader.u32().is_err() });
        assert_eq!(reader.pos, 5);
    }
}

#[test]
fn memory64_boundaries_and_tenth_byte() {
    for n in [0, 1u64 << 32, 1u64 << 63, u64::MAX] {
        let mut bytes = vec![];
        bald_binary_write::write_uleb128(&mut bytes, n);
        assert_eq!(Reader::new(&bytes).u64().unwrap(), n);
    }
    for n in [i64::MIN, -1, 0, 1i64 << 32, i64::MAX] {
        let mut bytes = vec![];
        bald_binary_write::write_sleb128(&mut bytes, n);
        assert_eq!(Reader::new(&bytes).i64().unwrap(), n);
    }
    for last in 0..=255u8 {
        let mut bytes = [0x80; 10];
        bytes[9] = last;
        assert_eq!(Reader::new(&bytes).u64().is_ok(), last <= 1);
        assert_eq!(Reader::new(&bytes).i64().is_ok(), last == 0 || last == 127);
    }
}
