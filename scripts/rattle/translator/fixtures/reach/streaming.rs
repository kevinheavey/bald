//! Exercise the public guards and the independent sparse file writer.
use bald_output_bytes::{SparseFileWriter, copy_bytes, copy_streaming};
use std::io::Write;

const CUTOFF: usize = 4 << 20;
const CHUNK: usize = 64 << 10;

fn check(bytes: &[u8], output: &mut [u8], len: usize, offset: usize, stream: bool) {
    let input = (offset * 13) & 63;
    let expected = &bytes[input..input + len];
    let start = 64 + offset;
    let end = start + len;
    let out = &mut output[..end + 64];
    out.fill(0xa5);
    if stream {
        copy_streaming(&mut out[start..end], expected);
    } else {
        copy_bytes(&mut out[start..end], expected);
    }
    assert_eq!(&out[start..end], expected);
    for &v in &out[..start] {
        assert_eq!(v, 0xa5);
    }
    for &v in &out[end..] {
        assert_eq!(v, 0xa5);
    }
}

fn main() {
    let mut bytes = vec![0u8; CUTOFF + 320];
    for (i, b) in bytes.iter_mut().enumerate() {
        *b = (i.wrapping_mul(0x9e37_79b1).rotate_left(13) >> 17) as u8;
    }
    let mut output = vec![0u8; bytes.len()];
    let mut streamed = 0usize;
    let mut ordinary = 0usize;
    for offset in 0..64usize {
        for len in [0, 1, 31, 32, 63, 64, 65, 257, CUTOFF - 1, CUTOFF, CUTOFF + 1, CUTOFF + 63] {
            check(&bytes, &mut output, len, offset, true);
            streamed += 1;
        }
        for len in 0..=257usize {
            check(&bytes, &mut output, len, offset, false);
            ordinary += 1;
        }
    }
    let mut file = std::fs::File::create("sparse.bin").unwrap();
    file.write_all(&[0xcc; 17]).unwrap();
    let mut writer = SparseFileWriter::new(&mut file).unwrap();
    let mut chunks = vec![0u8; 5 * CHUNK];
    chunks[..CHUNK].fill(0x42);
    chunks[3 * CHUNK..4 * CHUNK].fill(0x71);
    writer.write_all(&chunks).unwrap();
    writer.flush().unwrap();
    writer.write_all(&[0x1d; 13]).unwrap();
    writer.write_all(&chunks[CHUNK..2 * CHUNK]).unwrap();
    writer.flush().unwrap();
    println!("streamed={streamed} ordinary={ordinary}");
}
