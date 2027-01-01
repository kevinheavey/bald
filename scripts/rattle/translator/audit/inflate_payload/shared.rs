// Used only by the private, single-dispatch clients.
fn payload_word(input: &mut &[u8]) -> usize {
    let (bytes, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}

struct Job<'a> {
    room: usize,
    initial: u8,
    hold: u64,
    prefix: &'a [u8],
    input: &'a [u8],
    window: &'a [u8],
    size: usize,
    next: usize,
    have: usize,
}

fn next_job<'a>(src: &mut &'a [u8]) -> Job<'a> {
    let room = payload_word(src);
    let initial = payload_word(src);
    let hold = payload_word(src);
    let history = payload_word(src);
    let n = payload_word(src);
    let size = payload_word(src);
    let next = payload_word(src);
    let have = payload_word(src);
    assert!(size <= 32768);
    let (window, rest) = src.split_at(size + 64);
    let (prefix, bytes) = rest.split_at(history);
    let (input, rest) = bytes.split_at(n);
    *src = rest;
    assert!(initial < 8 && (room == 0 || (room >= 260 && n >= 15)));
    Job { room, initial: initial as u8, hold: hold as u64, prefix, input, window, size, next, have }
}

#[derive(Default)]
struct Status {
    mode: u8,
    rc: u8,
    error: u8,
    length: usize,
    offset: usize,
    was: usize,
    extra: usize,
    back: usize,
}

fn record_job(out: &mut Vec<u8>, job: &Job, r: &BitReader, t: &Status) {
    out.push(t.mode);
    out.push(t.rc);
    out.push(t.error);
    for n in [t.length, t.offset, t.was, t.extra, t.back] {
        out.extend_from_slice(&(n as u32).to_le_bytes());
    }
    let used = job.input.len() - r.bytes_remaining();
    assert_eq!(r.as_slice(), &job.input[used..]);
    out.extend_from_slice(&(used as u32).to_le_bytes());
    out.push(r.bits_in_buffer());
    out.extend_from_slice(&r.hold().to_le_bytes());
}

fn record_writer(out: &mut Vec<u8>, job: &Job, filled: usize, bytes: &[u8]) {
    assert_eq!(&bytes[..job.prefix.len()], job.prefix);
    assert_eq!(bytes.len(), job.prefix.len() + job.room);
    assert!(filled >= job.prefix.len() && filled <= bytes.len());
    out.extend_from_slice(&((filled - job.prefix.len()) as u32).to_le_bytes());
    // This includes any speculative writes after filled.
    out.extend_from_slice(&bytes[job.prefix.len()..]);
}
