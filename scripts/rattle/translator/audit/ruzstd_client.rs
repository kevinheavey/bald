//! Compare the library's frame and stream APIs, and Bald's exact
//! frame-boundary and output-length decisions appended by the driver.
use ruzstd::decoding::{FrameDecoder, StreamingDecoder};
use ruzstd::encoding::{CompressionLevel, compress_to_vec};
use std::io::Read;

fn record(output: &mut Vec<u8>, status: u8, bytes: &[u8]) {
    output.push(status);
    output.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    output.extend_from_slice(bytes);
}

fn main() {
    let input = std::fs::read("requests.bin").unwrap();
    let mut output = Vec::new();
    let mut rest = input.as_slice();
    while !rest.is_empty() {
        let op = rest[0];
        let n = u32::from_le_bytes(rest[1..5].try_into().unwrap()) as usize;
        let len = u32::from_le_bytes(rest[5..9].try_into().unwrap()) as usize;
        let data = &rest[9..9 + len];
        rest = &rest[9 + len..];
        match op {
            0 | 1 => {
                let mut storage = vec![0xa7; n + 2];
                let bytes = &mut storage[1..n + 1];
                if op == 0 {
                    let mut decoder = FrameDecoder::new();
                    if let Ok(written) = decoder.decode_all(data, bytes) {
                        assert!(written <= n);
                        let check = match decoder.get_checksum_from_data() {
                            None => 0,
                            Some(expected) if decoder.get_calculated_checksum() == Some(expected) => 1,
                            Some(_) => 2,
                        };
                        record(&mut output, check, &bytes[..written]);
                    } else {
                        record(&mut output, 3, &[]);
                    }
                } else if bald_shard(data, bytes) {
                    record(&mut output, 0, bytes);
                } else {
                    record(&mut output, 3, &[]);
                }
                assert_eq!(storage[0], 0xa7);
                assert_eq!(storage[n + 1], 0xa7);
            }
            2 => {
                if let Some(frame) = zstd_frame_len(data) {
                    record(&mut output, 0, &frame.to_le_bytes());
                } else {
                    record(&mut output, 3, &[]);
                }
            }
            3 | 4 => {
                let level = if op == 3 { CompressionLevel::Uncompressed } else { CompressionLevel::Fastest };
                let compressed = compress_to_vec(data, level);
                record(&mut output, 0, &compressed);
            }
            5 => {
                let mut value = Vec::new();
                let mut data = data;
                let decoder = StreamingDecoder::new(&mut data).unwrap();
                decoder.take(n as u64 + 1).read_to_end(&mut value).unwrap();
                assert!(value.len() <= n + 1);
                record(&mut output, 0, &value);
            }
            _ => panic!("unexpected test request"),
        }
    }
    std::fs::write("answers.bin", output.as_slice()).unwrap();
}
