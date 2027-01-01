// The audit appends the unchanged fast_zlib_member from Bald.
use std::hint::black_box;
use zlib_rs::{Inflate, InflateError, InflateFlush, Status};

fn run(op: u8, data: &[u8], output: &mut [u8]) -> (usize, usize) {
    if op == 0 {
        return fast_zlib_member(data, output).unwrap();
    }
    if op == 3 {
        assert!(fast_zlib_member(data, output).is_none());
        return (0, 0);
    }
    let mut dec = Inflate::new(true, 15);
    let (mut start, mut pos) = (0, 0);
    if op == 1 {
        let n = data.len() / 2;
        let step = dec.decompress(&data[..n], output, InflateFlush::NoFlush).unwrap();
        assert!(matches!(step, Status::Ok | Status::BufError));
        start = dec.total_in() as usize;
        pos = dec.total_out() as usize;
        assert!(start <= n);
    }
    let status = dec.decompress(&data[start..], &mut output[pos..], InflateFlush::Finish);
    if op == 2 {
        assert!(matches!(status, Err(InflateError::DataError)));
        assert_eq!(dec.error_message(), Some("incorrect data check"));
    } else {
        assert!(op == 1 && matches!(status, Ok(Status::StreamEnd)));
    }
    (dec.total_in() as usize, dec.total_out() as usize)
}

fn main() {
    let data = std::fs::read("case.bin").unwrap();
    let size = usize::from_le_bytes(data[8..16].try_into().unwrap());
    let mut guard = vec![0x5au8; size + 2];
    let mut counts = (0, 0);
    let rounds = data[3];
    assert!(rounds > 0);
    for i in 0..rounds {
        let output = &mut guard[1..=size];
        let result = run(data[0], black_box(&data[40..]), black_box(&mut *output));
        assert!(i == 0 || counts == result);
        counts = result;
        black_box(&*output);
    }
    assert!(guard[0] == 0x5a && guard[size + 1] == 0x5a);
    let mut reply = vec![0];
    reply.extend_from_slice(&counts.0.to_le_bytes());
    reply.extend_from_slice(&counts.1.to_le_bytes());
    std::fs::write("reply.bin", reply).unwrap();
    std::fs::write("bytes.bin", &guard[1..=size]).unwrap();
}
