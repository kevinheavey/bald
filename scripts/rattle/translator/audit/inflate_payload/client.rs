fn word(input: &mut &[u8]) -> usize {
    let (bytes, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}

fn take<'a>(input: &mut &'a [u8]) -> &'a [u8] {
    let n = word(input);
    let (bytes, rest) = input.split_at(n);
    *input = rest;
    bytes
}

fn widths(bytes: &[u8]) -> Vec<u16> {
    let mut v = Vec::new();
    for &n in bytes {
        v.push(n as u16);
    }
    v
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut src = data.as_slice();
    let mut out = Vec::new();
    while !src.is_empty() {
        let len = widths(take(&mut src));
        let dist = widths(take(&mut src));
        let jobs = take(&mut src);
        inflate_payload::payload(&len, &dist, jobs, &mut out);
    }
    std::fs::write("answers.bin", out).unwrap();
}
