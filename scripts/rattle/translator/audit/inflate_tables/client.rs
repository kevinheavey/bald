use inflate_tables::inspect;

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut src = &data[..];
    let mut out = Vec::new();
    while !src.is_empty() {
        let kind = src[0];
        let bits = src[1] as usize;
        let n = u16::from_le_bytes([src[2], src[3]]) as usize;
        let (bytes, next) = src[4..].split_at(n);
        src = next;
        let mut lens = Vec::new();
        let (capacity, max) = match kind {
            0 => (19, 7),
            1 => (288, 15),
            2 => (32, 15),
            3 | 4 => (0, 0),
            _ => panic!("bad type"),
        };
        assert!(n <= capacity);
        for &byte in bytes {
            assert!(byte <= max);
            lens.push(byte as u16);
        }
        inspect(kind, bits, &lens, &mut out);
    }
    std::fs::write("answers.bin", out).unwrap();
}
