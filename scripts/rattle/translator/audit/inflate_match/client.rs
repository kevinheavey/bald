// Pass the physical history and already-written bytes to the two verified
// match branches. Only the logical output is shared across capacities.
use inflate_match::{paired, Exit};
use inflate_writer::Writer;

fn word(input: &mut &[u8]) -> usize {
    let (bytes, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}

fn record(output: &mut Vec<u8>, writer: Writer, status: Exit) {
    let (kind, needed) = match status {
        Exit::Done => (0, 0),
        Exit::Short(missing) => (1, missing),
        Exit::TooFar => (2, 0),
    };
    output.push(kind);
    output.extend_from_slice(&(needed as u32).to_le_bytes());
    output.extend_from_slice(&(writer.filled as u32).to_le_bytes());
    output.extend_from_slice(&writer.buf[..writer.filled]);
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut answers = Vec::new();
    while !input.is_empty() {
        let size = word(&mut input);
        let head = word(&mut input);
        let have = word(&mut input);
        let filled = word(&mut input);
        let room = word(&mut input);
        let distance = word(&mut input);
        let len = word(&mut input);
        let (window, rest) = input.split_at(size + 64);
        let (prefix, rest) = rest.split_at(filled);
        input = rest;

        assert!(head <= have && have <= size && (have == size || head == have));
        assert!(len >= 3 && len <= 258 && distance >= 1 && distance <= 32768);
        let mut first = prefix.to_vec();
        first.extend_from_slice(&[0x34; 260]);
        let mut second = prefix.to_vec();
        second.extend_from_slice(&vec![0x9d; room]);
        let mut a = Writer { buf: first, filled };
        let mut b = Writer { buf: second, filled };
        let (fast, slow) = paired(&mut a, &mut b, window, size, head, have, distance as u16, len as u16);
        record(&mut answers, a, fast);
        record(&mut answers, b, slow);
    }
    std::fs::write("answers.bin", answers).unwrap();
}
