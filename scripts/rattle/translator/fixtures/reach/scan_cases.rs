// Same black-box checks for the production Rust API and the Rattle client.
// Include misaligned inputs, every first-zero position and zeroes outside
// the slice that must never be reported as a match.
pub fn exercise() {
    let mut start = 0usize;
    while start < 32 {
        let mut len = 0usize;
        while len <= 96 {
            let mut first = 0usize;
            while first <= len {
                let mut data = [0xffu8; 128];
                data[start + first..].fill(0);
                let bytes = &data[..start + len];
                let found = find_nul(&bytes[start..]);
                if first == len {
                    assert!(found.is_none());
                } else {
                    assert_eq!(found, Some(first));
                }
                let name = c_str(bytes, start as u32);
                assert_eq!(name, &bytes[start..start + first]);
                first += 1;
            }
            len += 1;
        }
        start += 1;
    }
    for len in [127usize, 128, 129, 255, 256, 257, 511, 512, 513] {
        let mut input = [0x81u8; 514];
        assert_eq!(find_nul(&input[..len]), None);
        let mut at = 0usize;
        while at < len {
            input[at] = 0;
            assert_eq!(find_nul(&input[..len]), Some(at));
            assert_eq!(c_str(&input[..len], 0).len(), at);
            input[at] = 0x81;
            at += 1;
        }
    }
    assert!(c_str(b"end", u32::MAX).is_empty());
}
