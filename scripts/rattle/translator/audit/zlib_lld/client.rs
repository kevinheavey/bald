// Only the two external fast returns can bring bytes into this client.
// The bounded decoder always starts with the original compressed input.
use dispatch::Outcome;

fn take<'a>(input: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (first, tail) = input.split_at(n);
    *input = tail;
    first
}

fn number(input: &mut &[u8]) -> usize {
    usize::from_le_bytes(take(input, 8).try_into().unwrap())
}

fn byte(input: &mut &[u8]) -> u8 {
    take(input, 1)[0]
}

fn reply(out: &mut Vec<u8>, route: u8, status: u8, message: &str, bytes: &[u8]) {
    out.push(route);
    out.push(status);
    out.extend_from_slice(&message.len().to_le_bytes());
    out.extend_from_slice(message.as_bytes());
    out.extend_from_slice(&bytes.len().to_le_bytes());
    out.extend_from_slice(bytes);
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let op = byte(&mut input);
        let size = number(&mut input) as u64;
        let n = number(&mut input);
        let ok = byte(&mut input);
        let written = number(&mut input);
        let native = (ok == 1).then_some(written);
        let z = (byte(&mut input), number(&mut input), number(&mut input));
        if op == 0 {
            out.push(dispatch::route(size, n, native, z));
            continue;
        }
        assert!(op == 1);
        let stream = take(&mut input, n);
        let len = number(&mut input);
        let snapshot = take(&mut input, len).to_vec();
        let (route, answer) = dispatch::inflate(size, stream, native, z, snapshot);
        match answer {
            Outcome::Oversized => {
                reply(&mut out, route, 255, &format!("implausible decompressed size {size}"), &[]);
            }
            Outcome::Done(bytes) => reply(&mut out, route, 4, "", &bytes),
            Outcome::Bad(e) => {
                let code = (e.status as i32 + 4) as u8;
                reply(&mut out, route, code, &format!("zlib: {e}"), &e.output);
            }
            Outcome::Short(bytes) => {
                let message = format!("decompressed size {} does not match header's {size}", bytes.len());
                reply(&mut out, route, 4, &message, &bytes);
            }
            Outcome::Inconsistent => panic!("wrong snapshot length"),
        }
    }
    std::fs::write("answers.bin", out).unwrap();
}
