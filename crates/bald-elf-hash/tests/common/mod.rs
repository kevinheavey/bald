pub fn check_terminators(
    hash_cstr: impl Fn(&[u8]) -> u32,
    hash: impl Fn(&[u8]) -> u32,
    reference: impl Fn(&[u8]) -> u32,
) {
    let data: Vec<u8> = (0..1024).map(|i| ((i * 117 + i / 256) % 255 + 1) as u8).collect();
    for start in 0..16 {
        for len in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257] {
            let mut storage = data.clone();
            for at in 0..len {
                storage[start + at] = 0;
                let name = &storage[start..start + len];
                assert_eq!(hash_cstr(name), reference(name), "start={start}, len={len}, nul={at}");
                assert_eq!(hash_cstr(name), hash(&name[..at]));
                storage[start + at] = data[start + at];
            }
            let name = &storage[start..start + len];
            assert_eq!(hash_cstr(name), reference(name), "unterminated start={start}, len={len}");
        }
    }
}

pub fn check_bytes(hash_cstr: impl Fn(&[u8]) -> u32, reference: impl Fn(&[u8]) -> u32) {
    for value in 0..=255u8 {
        let mut bytes = [value; 65];
        for at in 0..bytes.len() {
            bytes[at] = 0;
            assert_eq!(hash_cstr(&bytes), reference(&bytes), "byte={value}, nul={at}");
            bytes[at] = value;
        }
        assert_eq!(hash_cstr(&bytes), reference(&bytes));
    }
    for bytes in [
        &[0, 1, 1, 1][..],
        &[1, 0, 1, 1],
        &[1, 1, 0, 1],
        &[1, 1, 1, 0],
        &[0x80, 0x81, 0xfe, 0xff],
        &[0xff, 0xfe, 0x81, 0x80],
        b"printf\0ignored",
        b"\xff\x80\0\x01\x01\x01",
    ] {
        assert_eq!(hash_cstr(bytes), reference(bytes));
    }
}
