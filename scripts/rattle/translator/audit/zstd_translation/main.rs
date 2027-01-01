use std::io::Write;

fn number(src: &mut &[u8]) -> usize {
    let (a, rest) = src.split_at(8);
    *src = rest;
    u64::from_le_bytes(a.try_into().unwrap()) as usize
}

fn main() {
    let input = std::fs::read("requests.bin").unwrap();
    let mut src = input.as_slice();
    let mut output = Vec::new();
    let mut file = std::fs::File::create("answers.bin").unwrap();
    assert_eq!(reader::slice(b"abcd", 1).unwrap(), b"ab");
    assert_eq!(reader::inherent(0).unwrap_err(), "zstd: local checked");
    while !src.is_empty() {
        let initial = number(&mut src);
        let capacity = number(&mut src);
        let size = number(&mut src);
        let length = number(&mut src);
        let (frame, suffix) = src.split_at(length);
        src = suffix;
        let mut out = Vec::with_capacity(capacity);
        out.resize(initial, 0x79);
        let (result, left, bytes) = reader::decode(frame, size as u64, out);
        let (success, count, error) = match result {
            Ok(k) => (1u8, k, String::new()),
            Err(e) => (0u8, 0, e),
        };
        output.clear();
        output.push(success);
        for n in [count, left, bytes.capacity(), bytes.len(), error.len()] {
            output.extend_from_slice(&n.to_le_bytes());
        }
        output.extend_from_slice(error.as_bytes());
        output.extend_from_slice(&bytes);
        file.write_all(&output).unwrap();
    }
}
