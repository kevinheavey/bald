#[inline(never)]
fn checksum(seed: u32, data: &[u8]) -> u32 {
    adler::packed::adler32_avx2_help(seed, data)
}

fn word(data: &[u8]) -> u32 {
    u32::from_le_bytes(data[..4].try_into().unwrap())
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut input = requests.as_slice();
    let mut result = Vec::new();
    while !input.is_empty() {
        let len = word(input) as usize;
        let seed = word(&input[4..]);
        let align = word(&input[8..]) as usize;
        let count = word(&input[12..]);
        assert!(align < 32 && count > 0);
        let mut buf = vec![0xbdu8; len + 64];
        let start = 32 - (buf.as_ptr().addr() & 31) + align;
        let bytes = &mut buf[start..start + len];
        assert_eq!(bytes.as_ptr().addr() & 31, align);
        bytes.copy_from_slice(&input[16..16 + len]);
        input = &input[16 + len..];
        let mut sum = seed;
        for _ in 0..count {
            sum = checksum(sum, bytes);
        }
        result.extend_from_slice(&sum.to_le_bytes());
        assert_eq!(buf[start - 1], 0xbd);
        assert_eq!(buf[start + len], 0xbd);
    }
    std::fs::write("answers.bin", result.as_slice()).unwrap();
}
