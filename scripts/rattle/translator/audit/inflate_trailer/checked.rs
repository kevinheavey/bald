use inflate_bits::{InflateFlush, Mode, Stream, divided};
use inflate_window::Window;
use inflate_writer::Writer;

fn take<'a>(input: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (bytes, rest) = input.split_at(n);
    *input = rest;
    bytes
}

fn word(input: &mut &[u8]) -> usize {
    u32::from_le_bytes(take(input, 4).try_into().unwrap()) as usize
}

fn flush(input: &mut &[u8]) -> InflateFlush {
    match word(input) {
        0 => InflateFlush::NoFlush,
        2 => InflateFlush::SyncFlush,
        4 => InflateFlush::Finish,
        5 => InflateFlush::Block,
        6 => InflateFlush::Trees,
        _ => panic!("flush"),
    }
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut src = &requests[..];
    let mut log = Vec::new();
    while !src.is_empty() {
        let size = word(&mut src);
        let have = word(&mut src);
        let next = word(&mut src);
        let used = word(&mut src);
        let total = word(&mut src);
        let checksum = word(&mut src) as u32;
        let mut area = take(&mut src, have).to_vec();
        area.resize(size + 64, 0);
        let n = word(&mut src);
        let wire = take(&mut src, n);
        let at = word(&mut src);
        let cut = word(&mut src);
        let filled = word(&mut src);
        let room = word(&mut src);
        let buf = take(&mut src, room).to_vec();
        let first_flush = flush(&mut src);
        let retry_flush = flush(&mut src);
        assert!(wire.len() < 1 << 32 && buf.len() < 1 << 32);
        assert!(size > 0 && at + cut <= wire.len() && cut < 4 && filled <= buf.len());
        assert!(size <= 32768 && have <= size && next < size && next <= have);
        assert!(have == size || next == have);
        assert!(size + 64 <= area.len());
        let mut window = Window { buf: area, size, have, next };
        let mut stream = Stream {
            total_in: used as u64,
            total_out: total as u64,
            avail_in: 0,
            avail_out: 0,
            next_in: 0,
            next_out: 0,
            adler: checksum,
            data_type: 0,
        };
        let result = divided(
            wire,
            at,
            cut,
            total,
            checksum,
            Writer { buf, filled },
            &mut window,
            &mut stream,
            first_flush,
            retry_flush,
        );
        log.push(result.initial as u8);
        log.extend_from_slice(&result.visible.to_le_bytes());
        log.extend_from_slice(&result.current.to_le_bytes());
        log.push(result.status as u8);
        log.push(match result.mode {
            Mode::Check => 0,
            Mode::Done => 1,
            Mode::Bad => 2,
        });
        log.push(result.bits);
        log.extend_from_slice(&result.hold.to_le_bytes());
        log.extend_from_slice(&result.checksum.to_le_bytes());
        for val in [stream.total_in, stream.total_out, stream.next_in as u64, stream.next_out as u64] {
            log.extend_from_slice(&val.to_le_bytes());
        }
        for val in [
            stream.adler,
            stream.avail_in,
            stream.avail_out,
            stream.data_type,
            window.size as u32,
            window.have as u32,
            window.next as u32,
        ] {
            log.extend_from_slice(&val.to_le_bytes());
        }
        let msg = result.message.unwrap_or("");
        log.push(msg.len() as u8);
        log.extend_from_slice(msg.as_bytes());
        log.extend_from_slice(&window.buf[..window.have]);
    }
    std::fs::write("answers.bin", log).unwrap();
}
