// A single request per process. Every mode returns the entire output
// (including partial member buffers), counts and any typed diagnostic.
struct Case<'a> {
    op: u8,
    flags: u8,
    codec: u32,
    size: u64,
    align: u64,
    offset: u64,
    span: u64,
    wire: &'a [u8],
}

impl Case<'_> {
    fn expected_length(&self) -> u64 {
        if self.op == 16 { self.span } else { self.size }
    }

    fn header(&self) -> Shdr {
        Shdr {
            sh_name: 0,
            sh_type: if self.flags & 8 != 0 { SHT_NOBITS } else { 1 },
            sh_flags: if self.flags & 16 != 0 { SHF_COMPRESSED } else { 0 },
            sh_addr: 0,
            sh_offset: self.offset,
            sh_size: self.span,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: self.align,
            sh_entsize: 0,
        }
    }
}

#[derive(Debug, PartialEq)]
struct Reply {
    code: u8,
    first: u64,
    second: u64,
    message: String,
    bytes: Vec<u8>,
}

fn ok(bytes: Vec<u8>, first: u64, second: u64) -> Reply {
    Reply { code: 0, first, second, message: String::new(), bytes }
}

fn declined() -> Reply {
    Reply { code: 5, first: 0, second: 0, message: String::new(), bytes: Vec::new() }
}

fn optional(value: Option<Vec<u8>>) -> Reply {
    match value {
        Some(bytes) => ok(bytes, 0, 0),
        None => declined(),
    }
}

fn answer(value: Result<Vec<u8>>) -> Reply {
    match value {
        Ok(bytes) => ok(bytes, 0, 0),
        Err(e) => diagnostic(e),
    }
}

fn drive(c: &Case, par: &bald_par::Par) -> Reply {
    let wire = c.wire;
    let size = c.size;
    let lld = c.flags & 1 != 0;
    let elf32 = c.flags & 2 != 0;
    let legacy = c.flags & 4 != 0;
    match c.op {
        0 => answer(inflate_in(par, c.codec, size, wire)),
        1 => answer(Stream { ch_type: c.codec, size, bytes: wire, lld: false }.decode_eager(par)),
        2 => answer(inflate(c.codec, size, wire)),
        3 => answer(inflate_zlib(size, wire)),
        4 | 5 => {
            let mut buf = vec![0xa7; size as usize + 2];
            let out = &mut buf[1..size as usize + 1];
            let mut r = if c.op == 4 {
                match zlib_member(wire, out) {
                    Ok((consumed, produced)) => ok(Vec::new(), consumed as u64, produced as u64),
                    Err(e) => diagnostic(e),
                }
            } else {
                match fast_zlib_member(wire, out) {
                    Some((consumed, produced)) => ok(Vec::new(), consumed as u64, produced as u64),
                    None => declined(),
                }
            };
            assert_eq!(buf[0], 0xa7);
            assert_eq!(buf[size as usize + 1], 0xa7);
            r.bytes = buf[1..size as usize + 1].to_vec();
            r
        }
        6 => optional(sharded_zlib(par, size, wire)),
        7 => optional(sharded_zstd(par, size, wire)),
        8 | 12 | 13 => {
            let header = c.header();
            let (stream, alignment) = match compressed_stream(wire, &header, legacy, elf32, lld) {
                Ok(pair) => pair,
                Err(e) => return diagnostic(e),
            };
            if c.op == 12 {
                return match stream.check_size() {
                    Ok(()) => ok(vec![u8::from(stream.can_overlap_layout())], alignment, stream.size),
                    Err(e) => diagnostic(e),
                };
            }
            match if c.op == 13 { stream.decode_eager(par) } else { stream.decode() } {
                Ok(data) => ok(data, alignment, 0),
                Err(e) => diagnostic(e),
            }
        }
        9 => optional(if c.flags & 32 != 0 { elf32::inflate::<true>(wire) } else { elf32::inflate::<false>(wire) }),
        10 => answer(section_data(wire, &[c.header()], c.size as usize, "archive.o").map(|data| data.to_vec())),
        11 => match zstd_frame_len(wire) {
            Some(n) => ok(Vec::new(), n as u64, 0),
            None => declined(),
        },
        14 => optional(native_zstd(size, wire)),
        15 => optional(streaming_zstd(size as usize, wire)),
        16 => {
            assert_eq!(size, wire.len() as u64);
            let encoded = match c.codec {
                ELFCOMPRESS_ZLIB => output::zlib(par, wire, u8::try_from(c.align).unwrap()),
                ELFCOMPRESS_ZSTD => output::zstd(par, wire),
                _ => panic!("unknown encoding"),
            };
            ok(encoded, 0, 0)
        }
        17 => parse_object(par, c),
        _ => panic!("unknown operation"),
    }
}

fn main() {
    let input = std::fs::read("case.bin").unwrap();
    let threads = input[2] as usize;
    let iterations = input[3];
    let u64_at = |pos: usize| u64::from_le_bytes(input[pos..pos + 8].try_into().unwrap());
    let case = Case {
        op: input[0],
        flags: input[1],
        codec: u32::from_le_bytes(input[4..8].try_into().unwrap()),
        size: u64_at(8),
        align: u64_at(16),
        offset: u64_at(24),
        span: u64_at(32),
        wire: &input[40..],
    };
    let reply = execute(&case, threads, iterations);
    let mut header = vec![reply.code];
    header.extend_from_slice(&reply.first.to_le_bytes());
    header.extend_from_slice(&reply.second.to_le_bytes());
    header.extend_from_slice(reply.message.as_bytes());
    std::fs::write("reply.bin", &header).unwrap();
    std::fs::write("bytes.bin", &reply.bytes).unwrap();
}
