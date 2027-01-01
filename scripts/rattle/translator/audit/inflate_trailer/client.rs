use inflate_trailer::{Inflate, InflateError, InflateFlush, Status};

fn word(input: &mut &[u8]) -> usize {
    let (n, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(n.try_into().unwrap()) as usize
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut src = &requests[..];
    let mut log = Vec::new();
    while !src.is_empty() {
        let bits = word(&mut src);
        let calls = word(&mut src);
        let n = word(&mut src);
        let (wire, mut input) = src.split_at(n);
        let mut z = Inflate::new(true, bits as u8);
        for _ in 0..calls {
            let flush = match word(&mut input) {
                0 => InflateFlush::NoFlush,
                2 => InflateFlush::SyncFlush,
                4 => InflateFlush::Finish,
                5 => InflateFlush::Block,
                6 => InflateFlush::Trees,
                _ => panic!("flush"),
            };
            let end = word(&mut input);
            let room = word(&mut input);
            let mut buf = vec![0xe2; room + 2];
            let start = z.total_in() as usize;
            let result = z.decompress(&wire[start..end], &mut buf[1..room + 1], flush);
            let status = match result {
                Ok(Status::Ok) => 0i8,
                Ok(Status::StreamEnd) => 1,
                Ok(Status::BufError) => -5,
                Err(InflateError::DataError) => -3,
                _ => panic!("unexpected status"),
            };
            log.push(status as u8);
            log.extend_from_slice(&z.total_in().to_le_bytes());
            log.extend_from_slice(&z.total_out().to_le_bytes());
            let msg = z.error_message().unwrap_or("");
            log.push(msg.len() as u8);
            log.extend_from_slice(msg.as_bytes());
            z.record_tail(&mut log);
            log.extend_from_slice(&buf);
        }
        src = input;
    }
    std::fs::write("answers.bin", log).unwrap();
}
