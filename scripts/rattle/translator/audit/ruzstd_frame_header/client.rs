fn main() {
    let bytes = std::fs::read("requests.bin").unwrap();
    let mut input = bytes.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let (packet, tail) = input[1..].split_at(input[0] as usize);
        input = tail;
        ruzstd::inspect_frame_header(packet, &mut out);
    }
    std::fs::write("answers.bin", out).unwrap();
}
