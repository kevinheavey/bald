//! Framed binary input allows exactly the same bytes in both processes.
//! The audit appends the block loop from Bald including its checksum call.
use miniz_oxide::deflate::{compress_to_vec, compress_to_vec_zlib};
use miniz_oxide::inflate::{decompress_to_vec_with_limit, decompress_to_vec_zlib_with_limit};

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
        let arg = u32::from_le_bytes(rest[1..5].try_into().unwrap()) as usize;
        let len = u32::from_le_bytes(rest[5..9].try_into().unwrap()) as usize;
        let data = &rest[9..9 + len];
        rest = &rest[9 + len..];

        match op {
            0 | 1 => {
                let result = if op == 0 {
                    decompress_to_vec_with_limit(data, arg)
                } else {
                    decompress_to_vec_zlib_with_limit(data, arg)
                };
                match result {
                    Ok(plain) => record(&mut output, 0, &plain),
                    Err(e) => record(&mut output, e.status as u8, &e.output),
                }
            }
            2 | 3 => {
                let mut buf = vec![0xa7; arg + 2];
                let result = deflate_piece(data, &mut buf[1..arg + 1], op == 2);
                assert!(buf[0] == 0xa7 && buf[arg + 1] == 0xa7);
                record(&mut output, if result.is_some() { 0 } else { 1 }, &buf[1..arg + 1]);
                if let Some(sum) = result {
                    output.extend_from_slice(&sum.to_le_bytes());
                }
            }
            4 => record(&mut output, 0, &compress_to_vec(data, arg as u8)),
            5 => record(&mut output, 0, &compress_to_vec_zlib(data, arg as u8)),
            _ => panic!("unknown request"),
        }
    }
    std::fs::write("answers.bin", output.as_slice()).unwrap();
}
