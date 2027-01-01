// This driver is a regular client of the Cargo release API. All history
// enters the decoder through actual DEFLATE blocks and output boundaries.
use zlib_rs::{Inflate, InflateError, InflateFlush, Status};

fn word(input: &mut &[u8]) -> usize {
    let (bytes, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}

fn decode(
    answers: &mut Vec<u8>,
    z: &mut Inflate,
    input: &[u8],
    end: usize,
    capacity: usize,
    flush: InflateFlush,
) -> bool {
    let mut out = vec![0xd3; capacity + 137];
    let start = z.total_in() as usize;
    let before = z.total_out();
    let result = z.decompress(&input[start..end], &mut out[71..71 + capacity], flush);
    let status = match result {
        Ok(Status::Ok) => 0,
        Ok(Status::BufError) => 1,
        Ok(Status::StreamEnd) => 2,
        Err(InflateError::DataError) => 3,
        _ => panic!("unexpected stream status"),
    };
    assert!(out[..71].iter().chain(&out[71 + capacity..]).all(|&b| b == 0xd3));
    assert!(z.total_in() <= end as u64 && z.total_out() - before <= capacity as u64);
    let message = z.error_message().unwrap_or("").as_bytes();
    answers.push(status);
    answers.extend_from_slice(&z.total_in().to_le_bytes());
    answers.extend_from_slice(&z.total_out().to_le_bytes());
    answers.push(message.len().try_into().unwrap());
    answers.extend_from_slice(message);
    answers.extend_from_slice(&out[71..71 + capacity]);
    status <= 1
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut answers = Vec::new();
    while !input.is_empty() {
        let bits = word(&mut input) as u8;
        let prior = word(&mut input);
        let seed = word(&mut input);
        let room = word(&mut input);
        let size = word(&mut input);
        let (stream, rest) = input.split_at(size);
        input = rest;
        let mut z = Inflate::new(true, bits);
        let mut produced = 0;
        let mut end = 2;
        while produced < prior {
            let n = (prior - produced).min(1 << bits);
            end += n + 5;
            decode(&mut answers, &mut z, stream, end, n, InflateFlush::NoFlush);
            produced += n;
        }
        if decode(&mut answers, &mut z, stream, size, seed + room, InflateFlush::Finish) {
            decode(&mut answers, &mut z, stream, size, 260, InflateFlush::Finish);
        }
    }
    std::fs::write("answers.bin", answers).unwrap();
}
