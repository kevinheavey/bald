// The same client calls the Cargo dependency and the checked function.
use zlib_rs::adler32::adler32_combine;

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    assert_eq!(requests.len() % 16, 0);
    let mut answers = Vec::new();
    for input in requests.chunks_exact(16) {
        let left = u32::from_le_bytes(input[..4].try_into().unwrap());
        let right = u32::from_le_bytes(input[4..8].try_into().unwrap());
        let len = u64::from_le_bytes(input[8..].try_into().unwrap());
        answers.extend_from_slice(&adler32_combine(left, right, len).to_le_bytes());
    }
    std::fs::write("answers.bin", answers.as_slice()).unwrap();
}
