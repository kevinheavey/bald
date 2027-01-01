// The two external decoders supply their own statuses and complete
// output snapshots from the observed calls. Recompute all miniz calls
// in this checked graph. No expected miniz status or output is input.
use members::{Counts, Decision, FAST_ZLIB_MIN};

const SKIP: Counts = (255, 0, 0);

fn take<'a>(input: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (first, next) = input.split_at(n);
    *input = next;
    first
}

fn byte(input: &mut &[u8]) -> u8 {
    take(input, 1)[0]
}

fn read(input: &mut &[u8]) -> usize {
    usize::from_le_bytes(take(input, 8).try_into().unwrap())
}

fn counts(input: &mut &[u8]) -> Counts {
    (byte(input), read(input), read(input))
}

fn native_count(input: &mut &[u8]) -> Option<usize> {
    let ok = byte(input);
    let n = read(input);
    (ok == 1).then_some(n)
}

fn decision(log: &mut Vec<u8>, d: Decision) {
    log.push(d.0);
    for n in [d.1, d.2, d.3] {
        log.extend_from_slice(&n.to_le_bytes());
    }
}

fn miniz(stream: &[u8], out: &mut [u8]) -> Counts {
    // FALLBACK
    ((status as i32 + 4) as u8, consumed, produced)
}

fn restore(input: &mut &[u8], out: &mut [u8]) -> Counts {
    let step = counts(input);
    assert!(step.0 != 255 && step.2 <= out.len());
    out.copy_from_slice(take(input, out.len()));
    step
}

fn replay(size: usize, original: &[u8], mut calls: &[u8], log: &mut Vec<u8>) {
    let mut rows = Vec::new();
    let mut out = Vec::new();
    let mut native = None;
    if members::plausible(size as u64, original.len()) {
        out = vec![0; size];
        if size >= FAST_ZLIB_MIN {
            let (code, _, n) = restore(&mut calls, &mut out);
            native = (code == 0).then_some(n);
        }
        if !members::native_zlib(size, native) {
            let mut stream = original;
            let mut written = 0;
            loop {
                let window = &mut out[written..];
                let mut z = SKIP;
                let mut m = SKIP;
                if window.len() >= FAST_ZLIB_MIN {
                    z = restore(&mut calls, window);
                }
                if z == SKIP || members::fast_zlib_member(z).is_none() {
                    m = miniz(stream, window);
                    log.push(m.0);
                    log.extend_from_slice(&m.1.to_le_bytes());
                    log.extend_from_slice(&m.2.to_le_bytes());
                    log.extend_from_slice(window);
                }
                rows.push((z, m));
                let (status, consumed, produced) = members::zlib_member(window.len(), (z, m));
                if status != 0 {
                    break;
                }
                written += produced;
                stream = &stream[consumed..];
                if written == size || stream.is_empty() {
                    break;
                }
            }
        }
    }
    let d = members::inflate_zlib(size as u64, original, native, &rows);
    assert!(calls.is_empty() && d.3 == rows.len() && d.0 != 4);
    decision(log, d);
    if d.0 == 0 {
        log.extend_from_slice(&out);
    }
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut input = requests.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let op = byte(&mut input);
        let size = read(&mut input);
        let n = read(&mut input);
        match op {
            0 => {
                out.push(members::plausible(size as u64, n) as u8);
                out.push(members::native_zlib(size, native_count(&mut input)) as u8);
            }
            1 => {
                let original = take(&mut input, n);
                let count = read(&mut input);
                replay(size, original, take(&mut input, count), &mut out);
            }
            2 => {
                let bytes = take(&mut input, n);
                let native = native_count(&mut input);
                let count = read(&mut input);
                let mut rows = Vec::new();
                for _ in 0..count {
                    rows.push((counts(&mut input), counts(&mut input)));
                }
                decision(&mut out, members::inflate_zlib(size as u64, bytes, native, &rows));
            }
            _ => panic!("unknown query"),
        }
    }
    std::fs::write("answers.bin", out).unwrap();
}
