// Fixed-width records followed by the corresponding byte slice.
// The Rust build also checks the public optimized Cargo implementation.
use adler::adler32_rust;
use encproof::{adler32_combine, zlib_header};
use scanframe::{shard_output_size, split, zstd_frame_len};

fn word(bytes: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap())
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut answers = Vec::new();
    while !input.is_empty() {
        let a = word(input, 1);
        let b = word(input, 9);
        let c = word(input, 17);
        let d = word(input, 25);
        let n = word(input, 33) as usize;
        let bytes = &input[41..41 + n];
        let answer = match input[0] {
            0 => {
                let checksum = adler32_rust(a as u32, bytes);
                // CARGO_CHECKSUM
                checksum as u64
            }
            1 => {
                let checksum = adler32_combine(a as u32, b as u32, c as usize);
                // CARGO_COMBINE
                checksum as u64
            }
            2 => u16::from_be_bytes(zlib_header(a as u8)) as u64,
            3 => zstd_frame_len(bytes).unwrap_or(usize::MAX) as u64,
            4 => shard_output_size(a, b as usize, c as usize, d as usize).unwrap_or(usize::MAX) as u64,
            5 => {
                if let Some(frames) = split(a as usize, bytes) {
                    answers.extend_from_slice(&frames.len().to_le_bytes());
                    let mut rest = bytes;
                    for frame in frames {
                        answers.extend_from_slice(&frame.len().to_le_bytes());
                        assert_eq!(frame, &rest[..frame.len()]);
                        rest = &rest[frame.len()..];
                    }
                    assert!(rest.is_empty());
                    input = &input[41 + n..];
                    continue;
                }
                u64::MAX
            }
            _ => panic!("invalid request"),
        };
        answers.extend_from_slice(&answer.to_le_bytes());
        input = &input[41 + n..];
    }
    std::fs::write("answers.bin", answers.as_slice()).unwrap();
}
