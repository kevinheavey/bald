fn word(input: &mut &[u8]) -> usize {
    let (bytes, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut src = data.as_slice();
    let mut out = Vec::new();
    while !src.is_empty() {
        let size = word(&mut src);
        let cut = word(&mut src);
        let (bytes, rest) = src.split_at(size);
        src = rest;
        inflate_bits::inspect(bytes, cut, &mut out);
    }
    std::fs::write("answers.bin", out).unwrap();
}
