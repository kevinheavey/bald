//! Exercise the same destination trait as the shard worker. Include the
//! entire destination in the reply on both success and failure.
use std::io::Write;

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut data = requests.as_slice();
    let mut replies = std::io::stdout();
    let decode = |bytes: &mut [u8], frame: &[u8]| zstd_safe::decompress(&mut *bytes, frame);
    while !data.is_empty() {
        let op = word(data);
        let size = word(&data[4..]) as usize;
        let capacity = word(&data[8..]) as usize;
        let prefix = word(&data[12..]) as usize;
        let level = word(&data[16..]) as i32;
        let (src, rest) = data[20..].split_at(size);
        data = rest;
        let mut guarded = vec![0xa5u8; prefix + capacity + 33];
        let bytes = &mut guarded[prefix..prefix + capacity];
        let status = match op {
            0 => decode(bytes, src),
            1 => zstd_safe::compress(&mut *bytes, src, level),
            _ => panic!("unexpected operation"),
        };
        let (kind, code) = match status {
            Ok(written) => (0u8, written),
            Err(code) => (1u8, code),
        };
        replies.write_all(&[kind]).unwrap();
        replies.write_all(&code.to_le_bytes()).unwrap();
        replies.write_all(&guarded).unwrap();
    }
}
