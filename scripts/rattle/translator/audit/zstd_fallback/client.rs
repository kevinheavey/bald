// The stock, checked Rust decoder runs here. The native path is
// represented by its external return values, cursor trace and bytes.
fn decode(
    log: &mut Journal,
    choice: u8,
    size: u64,
    stream: &[u8],
    native: &[u8],
    started: &mut bool,
) -> Result<Vec<u8>, (u8, String)> {
    if size > 1 << 32 {
        assert_eq!(choice, 0);
        return Err((2, format!("implausible decompressed size {size}")));
    }
    match choice {
        1 => return Err((1, "missing zstd frame".to_string())),
        2 => {
            assert_eq!(native.len() as u64, size);
            return Ok(native.to_vec());
        }
        3 => {
            let len = size as usize;
@FIXED@
        }
        4 => (),
        _ => panic!("invalid route"),
    }

    *started = true;
    use std::io::Read;
    let mut out = Vec::new();
    let mut rest = stream;
    loop {
        let (kind, count) = progress::next(size, out.len(), rest);
        match kind {
            0 => return Ok(out),
            1 => return Err((2, format!("decompressed size {} does not match header's {size}", out.len()))),
            2 => return Err((3, "truncated zstd skippable frame".to_string())),
            5 => {
                rest = &rest[count..];
                log.record(5, stream.len() - rest.len(), count, &out);
            }
            6 => {
                let limit = count as u64;
@STREAM@
            }
            _ => panic!("invalid progress"),
        }
    }
}

fn number(input: &mut &[u8]) -> usize {
    let (value, tail) = input.split_at(8);
    *input = tail;
    usize::from_le_bytes(value.try_into().unwrap())
}

fn byte(input: &mut &[u8]) -> u8 {
    let (first, tail) = input.split_first().unwrap();
    *input = tail;
    *first
}

fn bytes<'a>(input: &mut &'a [u8]) -> &'a [u8] {
    let n = number(input);
    let (value, tail) = input.split_at(n);
    *input = tail;
    value
}

fn decision(reply: &mut Vec<u8>, d: progress::Decision) {
    reply.push(d.0);
    append_size(reply, d.1);
    append_size(reply, d.2);
    append_size(reply, d.3);
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut raw = requests.as_slice();
    let mut reply = Vec::<u8>::new();
    while !raw.is_empty() {
        let op = byte(&mut raw);
        let size = number(&mut raw) as u64;
        let wire = bytes(&mut raw);
        if op == 1 {
            assert!(size <= 1 << 32);
            let mut rows = Vec::<progress::Row>::new();
            for _ in 0..number(&mut raw) {
                rows.push((byte(&mut raw), number(&mut raw), number(&mut raw), number(&mut raw)));
            }
            decision(&mut reply, progress::replay(size, wire, &rows));
            continue;
        }
        if op == 2 {
            assert!(size <= 1 << 32);
            let written = number(&mut raw);
            let (kind, amount) = progress::next(size, written, wire);
            reply.push(kind);
            append_size(&mut reply, amount);
            continue;
        }
        if op == 3 {
            assert!(size <= 8 << 20);
            let mut dst = vec![0; size as usize];
            let valid = zstd(wire, &mut dst);
            reply.push(u8::from(valid));
            blob(&mut reply, &dst);
            continue;
        }
        if op == 4 {
            let first = byte(&mut raw) == 1;
            let kept = number(&mut raw);
            let maximum = number(&mut raw);
            let got = number(&mut raw);
            reply.push(progress::space(size as usize, first));
            append_size(&mut reply, progress::room(size as usize, kept, maximum));
            append_size(&mut reply, progress::ceiling(maximum, got));
            continue;
        }
        assert_eq!(op, 0);
        let fixed = number(&mut raw);
        let bulk = if fixed == usize::MAX { None } else { Some(fixed) };
        let mut native = Vec::<flow::Call>::new();
        for _ in 0..number(&mut raw) {
            native.push((number(&mut raw), number(&mut raw), number(&mut raw), byte(&mut raw)));
        }
        let accepted = bytes(&mut raw);
        let route = flow::path(size, wire.len(), bulk, &native);
        let mut log = Journal::new();
        let mut started = false;
        let result = decode(&mut log, route, size, wire, accepted, &mut started);
        reply.push(route);
        match result {
            Ok(plain) => {
                reply.push(0);
                blob(&mut reply, &[]);
                blob(&mut reply, &plain);
            }
            Err((code, text)) => {
                reply.push(code);
                blob(&mut reply, text.as_bytes());
                blob(&mut reply, &[]);
            }
        }
        log.save(&mut reply);
        reply.push(u8::from(started));
        if started {
            assert!(size <= 1 << 32);
            decision(&mut reply, progress::replay(size, wire, &log.rows));
        }
    }
    std::fs::write("answers.bin", reply).unwrap();
}
