// Drive the stable zlib-rs state machines, including resets and dictionary
// recovery. The Python side validates each cursor and the full wire format.
use zlib_rs::{
    Deflate, DeflateConfig, DeflateError, DeflateFlush, Inflate, InflateError, InflateFlush, Status, Strategy,
};

struct Sample<'a> {
    wrap: u8,
    bits: u8,
    level: u8,
    memory: u8,
    strategy: u8,
    flush: u8,
    change: u8,
    mode: u8,
    plain: &'a [u8],
    dictionary: &'a [u8],
}

fn word(dst: &mut Vec<u8>, x: u32) {
    dst.extend_from_slice(&x.to_le_bytes());
}

fn status(s: Status) -> u8 {
    match s {
        Status::Ok => 0,
        Status::BufError => 1,
        Status::StreamEnd => 2,
    }
}

struct Event {
    tag: u8,
    code: u8,
    arg: u32,
    supplied: usize,
    capacity: usize,
}

impl Event {
    fn record(&self, dst: &mut Vec<u8>, used: u64, written: u64, error: Option<&str>) {
        dst.push(self.tag);
        dst.push(self.code);
        word(dst, self.arg);
        word(dst, self.supplied as u32);
        word(dst, self.capacity as u32);
        dst.extend_from_slice(&used.to_le_bytes());
        dst.extend_from_slice(&written.to_le_bytes());
        if let Some(message) = error {
            word(dst, message.len() as u32);
            dst.extend_from_slice(message.as_bytes());
        } else {
            word(dst, u32::MAX);
        }
    }

    fn deflate(&self, dst: &mut Vec<u8>, z: &Deflate) {
        self.record(dst, z.total_in(), z.total_out(), z.error_message());
    }

    fn inflate(&self, dst: &mut Vec<u8>, z: &Inflate) {
        self.record(dst, z.total_in(), z.total_out(), z.error_message());
    }
}

fn deflate_code(result: Result<Status, DeflateError>) -> u8 {
    match result {
        Ok(s) => status(s),
        Err(DeflateError::StreamError) => 4,
        Err(DeflateError::DataError) => 5,
        Err(DeflateError::MemError) => 6,
    }
}

fn inflate_code(result: Result<Status, InflateError>) -> (u8, u32) {
    match result {
        Ok(s) => (status(s), 0),
        Err(InflateError::NeedDict { dict_id }) => (3, dict_id),
        Err(InflateError::StreamError) => (4, 0),
        Err(InflateError::DataError) => (5, 0),
        Err(InflateError::MemError) => (6, 0),
    }
}

fn write_block(
    dst: &mut Vec<u8>,
    z: &mut Deflate,
    data: &[u8],
    capacity: usize,
    flush: DeflateFlush,
    bytes: &mut Vec<u8>,
) -> Status {
    let start = z.total_in() as usize;
    let at = z.total_out() as usize;
    let mut guard = vec![0xa7; capacity + 2];
    let supplied = data.len() - start;
    let result = z.compress(&data[start..], &mut guard[1..capacity + 1], flush);
    let code = deflate_code(result);
    Event { tag: 0, code, arg: flush as u32, supplied, capacity }.deflate(dst, z);
    let end = z.total_out() as usize;
    assert!(guard[0] == 0xa7 && guard[capacity + 1] == 0xa7);
    assert!((start as u64..=data.len() as u64).contains(&z.total_in()));
    assert!(at == bytes.len() && (at..=at + capacity).contains(&end));
    bytes.extend_from_slice(&guard[1..1 + end - at]);
    result.unwrap()
}

fn encode(dst: &mut Vec<u8>, z: &mut Deflate, s: &Sample, plain: &[u8]) -> Vec<u8> {
    assert_eq!((z.total_in(), z.total_out()), (0, 0));
    let mut wire = Vec::new();
    if !s.dictionary.is_empty() {
        let arg = z.set_dictionary(s.dictionary).unwrap();
        Event { tag: 2, code: 0, arg, supplied: s.dictionary.len(), capacity: 0 }.deflate(dst, z);
    }
    if !plain.is_empty() {
        let n = plain.len().div_ceil(2);
        let flush = DeflateFlush::try_from(s.flush as i32).unwrap();
        let status = write_block(dst, z, &plain[..n], 2 * n + 1024, flush, &mut wire);
        assert!(status == Status::Ok && z.total_in() as usize == n);
        if s.change != 0 {
            for level in [11, s.change as i32] {
                let code = deflate_code(z.set_level(level));
                Event { tag: 3, code, arg: level as u32, supplied: 0, capacity: 0 }.deflate(dst, z);
            }
        }
    }
    for capacity in [0, 1, 2, 3, 7, 16, 65, 258, 4096] {
        let status = write_block(dst, z, plain, capacity, DeflateFlush::Finish, &mut wire);
        if status == Status::StreamEnd {
            return wire;
        }
    }
    let status = write_block(dst, z, plain, 2 * plain.len() + 1024, DeflateFlush::Finish, &mut wire);
    assert!(status == Status::StreamEnd);
    wire
}

fn decode(dst: &mut Vec<u8>, z: &mut Inflate, s: &Sample, wire: &[u8], plain: &[u8]) {
    assert_eq!((z.total_in(), z.total_out()), (0, 0));
    let mut input = wire.to_vec();
    // Bytes belonging to a following member must remain unconsumed.
    input.extend_from_slice(&[120, 1, 3, 0, 0, 0, 0, 1]);
    let mut bytes = Vec::new();
    let limits = [0usize, 1, 2, 4, 7, 16, 31, 64, 258, 1024];
    let mut finished = false;
    for i in 0..4096 {
        let start = z.total_in() as usize;
        let at = z.total_out() as usize;
        let chunk = limits.get(i).copied().unwrap_or(2047);
        let end = (start + chunk).min(input.len());
        let capacity = if i < limits.len() { limits[(i + 1) % limits.len()] } else { 3839 };
        let flush = match s.mode {
            0 => InflateFlush::NoFlush,
            1 => InflateFlush::SyncFlush,
            2 => InflateFlush::Block,
            3 => InflateFlush::Trees,
            _ => InflateFlush::Finish,
        };
        let mut guard = vec![0xb6; capacity + 2];
        let result = z.decompress(&input[start..end], &mut guard[1..1 + capacity], flush);
        let (code, arg) = inflate_code(result);
        Event { tag: 1, code, arg, supplied: end - start, capacity }.inflate(dst, z);
        let written = z.total_out() as usize;
        assert!(guard[0] == 0xb6 && guard[capacity + 1] == 0xb6);
        assert!((start as u64..=end as u64).contains(&z.total_in()));
        assert!(at == bytes.len() && (at..=at + capacity).contains(&written));
        bytes.extend_from_slice(&guard[1..1 + written - at]);
        match result {
            Ok(Status::StreamEnd) => {
                finished = true;
                break;
            }
            Ok(_) => {}
            Err(InflateError::NeedDict { .. }) => {
                assert!(!s.dictionary.is_empty());
                let mut wrong = s.dictionary.to_vec();
                wrong[0] ^= 1;
                for dict in [wrong.as_slice(), s.dictionary] {
                    let (code, arg) = match z.set_dictionary(dict) {
                        Ok(sum) => (0, sum),
                        Err(e) => inflate_code(Err(e)),
                    };
                    Event { tag: 4, code, arg, supplied: dict.len(), capacity: 0 }.inflate(dst, z);
                }
            }
            Err(_) => {
                // Preserve diagnostics and partial writes even for input
                // the independent decoder accepts.
                finished = true;
                break;
            }
        }
    }
    assert!(finished && bytes.len() <= plain.len());
    dst.push(255);
    word(dst, wire.len() as u32);
    word(dst, bytes.len() as u32);
    dst.extend_from_slice(wire);
    dst.extend_from_slice(&bytes);
}

fn exercise(dst: &mut Vec<u8>, s: &Sample) {
    let window_bits = match s.wrap {
        0 => -(s.bits as i32),
        1 => s.bits as i32,
        _ => s.bits as i32 + 16,
    };
    let mut encoder = Deflate::new_with_config(DeflateConfig {
        level: s.level as i32,
        window_bits,
        strategy: Strategy::try_from(s.strategy as i32).unwrap(),
        mem_level: s.memory as i32,
        ..DeflateConfig::default()
    });
    let mut decoder = Inflate::new(s.wrap != 0, window_bits.unsigned_abs() as u8);
    let wire = encode(dst, &mut encoder, s, s.plain);
    decode(dst, &mut decoder, s, &wire, s.plain);
    encoder.reset();
    if s.wrap == 2 {
        decoder = Inflate::new(true, 47);
    } else {
        decoder.reset(s.wrap == 1);
    }
    let tail = &s.plain[s.plain.len() / 3..];
    let second = encode(dst, &mut encoder, s, tail);
    decode(dst, &mut decoder, s, &second, tail);
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut src = data.as_slice();
    let mut dst = Vec::new();
    while !src.is_empty() {
        let n = u32::from_le_bytes(src[8..12].try_into().unwrap()) as usize;
        let k = u32::from_le_bytes(src[12..16].try_into().unwrap()) as usize;
        let s = Sample {
            wrap: src[0],
            bits: src[1],
            level: src[2],
            memory: src[3],
            strategy: src[4],
            flush: src[5],
            change: src[6],
            mode: src[7],
            plain: &src[16..16 + n],
            dictionary: &src[16 + n..16 + n + k],
        };
        exercise(&mut dst, &s);
        src = &src[16 + n + k..];
    }
    std::fs::write("answers.bin", dst.as_slice()).unwrap();
}
