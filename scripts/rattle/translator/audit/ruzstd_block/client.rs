fn word(input: &mut &[u8]) -> usize {
    let (bytes, tail) = input.split_at(4);
    *input = tail;
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}

fn main() {
    let bytes = std::fs::read("requests.bin").unwrap();
    let mut input = bytes.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let cap = word(&mut input);
        let head = word(&mut input);
        let count = word(&mut input);
        let mut chunks = Vec::new();
        for _ in 0..count {
            let size = word(&mut input);
            let (chunk, rest) = input.split_at(size);
            input = rest;
            chunks.push(chunk);
        }
        ruzstd::inspect_blocks(cap, head, chunks, &mut out);
    }
    std::fs::write("answers.bin", out).unwrap();
}
