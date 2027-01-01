// Same driver against Cargo, the staged Rust control, and the generated
// package. The audit appends Bald's complete fast_zlib_member.
use zlib_rs::adler32::{adler32, adler32_combine};
use zlib_rs::crc32::{crc32, crc32_combine};
use zlib_rs::{Inflate, InflateError, InflateFlush, Status};

fn word(dst: &mut Vec<u8>, n: u32) {
    dst.extend_from_slice(&n.to_le_bytes());
}

fn checksums(dst: &mut Vec<u8>, src: &[u8], split: usize, seed: u32) {
    let (a, b) = src.split_at(split);
    let left = adler32(seed, a);
    let right = adler32(1, b);
    word(dst, adler32(seed, src));
    word(dst, left);
    word(dst, right);
    word(dst, adler32_combine(left, right, b.len() as u64));
    word(dst, adler32(left, b));
    word(dst, crc32(seed, src));
    word(dst, crc32_combine(crc32(seed, a), crc32(0, b), b.len() as u64));
}

fn step(dst: &mut Vec<u8>, z: &Inflate, result: Result<Status, InflateError>) {
    let (code, dict) = match result {
        Ok(Status::Ok) => (0, 0),
        Ok(Status::BufError) => (1, 0),
        Ok(Status::StreamEnd) => (2, 0),
        Err(InflateError::NeedDict { dict_id }) => (3, dict_id),
        Err(InflateError::StreamError) => (4, 0),
        Err(InflateError::DataError) => (5, 0),
        Err(InflateError::MemError) => (6, 0),
    };
    dst.push(code);
    word(dst, dict);
    dst.extend_from_slice(&z.total_in().to_le_bytes());
    dst.extend_from_slice(&z.total_out().to_le_bytes());
    if let Some(message) = z.error_message() {
        dst.push(1);
        word(dst, message.len() as u32);
        dst.extend_from_slice(message.as_bytes());
    } else {
        dst.push(0);
    }
}

fn decode(dst: &mut Vec<u8>, op: u8, src: &[u8], out: &mut [u8], first: usize, limit: usize) {
    let mut z = Inflate::new(op != 2, if op == 3 { 31 } else { 15 });
    if op == 4 {
        let result = z.decompress(&src[..first], &mut out[..limit], InflateFlush::NoFlush);
        step(dst, &z, result);
        assert!(matches!(result, Ok(Status::Ok) | Ok(Status::BufError)));
        assert!(z.total_in() <= first as u64 && z.total_out() <= limit as u64);
    }
    let start = z.total_in() as usize;
    let written = z.total_out() as usize;
    let result = z.decompress(&src[start..], &mut out[written..], InflateFlush::Finish);
    step(dst, &z, result);
    assert!(z.total_in() <= src.len() as u64 && z.total_out() <= out.len() as u64);
    if op == 1 {
        let mut other = vec![0xa7u8; out.len()];
        let counts = fast_zlib_member(src, &mut other);
        let accepted = result == Ok(Status::StreamEnd) && z.total_in() != 0;
        assert!(counts.is_some() == accepted);
        if let Some((used, produced)) = counts {
            assert!(z.total_in() == used as u64 && z.total_out() == produced as u64);
        }
        // Even an unsuccessful attempt may have filled part of the buffer.
        assert!(out == other.as_slice());
    }
    dst.extend_from_slice(out);
}

fn aligned(buf: &[u8], offset: usize) -> usize {
    let address = buf.as_ptr().addr();
    let n = 32 - (address & 31) + offset;
    assert!((buf[n..].as_ptr().addr() & 31) == offset);
    n
}

fn value(input: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(input[i..i + 4].try_into().unwrap())
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut source = data.as_slice();
    let mut dst = Vec::new();
    while !source.is_empty() {
        let op = source[0];
        let offset = value(source, 1) as usize;
        let seed = value(source, 5);
        let split = value(source, 9) as usize;
        let capacity = value(source, 13) as usize;
        let len = value(source, 17) as usize;
        let payload = &source[21..21 + len];
        source = &source[21 + len..];

        let mut buf = vec![0xbdu8; len + 64];
        let begin = aligned(&buf, offset);
        buf[begin..begin + len].copy_from_slice(payload);
        let src = &buf[begin..begin + len];
        if op == 0 {
            checksums(&mut dst, src, split, seed);
        } else {
            let mut output = vec![0xa7u8; capacity + 64];
            let lo = aligned(&output, 31 - offset);
            decode(&mut dst, op, src, &mut output[lo..lo + capacity], split, seed as usize);
            assert!(output[..lo].iter().all(|&b| b == 0xa7));
            assert!(output[lo + capacity..].iter().all(|&b| b == 0xa7));
        }
        assert!(src == payload);
        assert!(buf[..begin].iter().all(|&b| b == 0xbd));
        assert!(buf[begin + len..].iter().all(|&b| b == 0xbd));
    }
    std::fs::write("answers.bin", dst.as_slice()).unwrap();
}
