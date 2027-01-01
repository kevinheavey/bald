use ruzstd::bit_io::BitReaderReversed;
use ruzstd::huff0::{HuffmanDecoder, HuffmanTable, snapshot};

fn take<'a>(source: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (head, rest) = source.split_at(n);
    *source = rest;
    head
}

fn field<'a>(source: &mut &'a [u8]) -> &'a [u8] {
    let n = u32::from_le_bytes(take(source, 4).try_into().unwrap());
    take(source, n as usize)
}

fn decode(out: &mut Vec<u8>, t: &HuffmanTable, raw: &[u8], steps: u16) {
    let mut bits = BitReaderReversed::new(raw);
    let mut d = HuffmanDecoder::new(t);
    out.extend_from_slice(&d.state.to_le_bytes());
    for i in 0..=steps {
        let width = if i == 0 {
            d.init_state(&mut bits)
        } else {
            d.next_state(&mut bits)
        };
        out.push(width);
        out.push(d.decode_symbol());
        out.extend_from_slice(&d.state.to_le_bytes());
        out.extend_from_slice(&bits.bits_remaining().to_le_bytes());
    }
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut input = requests.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let steps = u16::from_le_bytes(take(&mut input, 2).try_into().unwrap());
        let previous = field(&mut input);
        let wire = field(&mut input);
        let payload = field(&mut input);
        let mut t = HuffmanTable::new();
        if !previous.is_empty() {
            t.build_decoder(previous).unwrap();
        }
        let result = t.build_decoder(wire);
        let (used, error) = match &result {
            Ok(n) => (*n, String::new()),
            Err(reason) => (0, format!("{reason:?}")),
        };
        out.extend_from_slice(&used.to_le_bytes());
        out.extend_from_slice(&(error.len() as u32).to_le_bytes());
        out.extend_from_slice(error.as_bytes());
        snapshot(&t, &mut out);
        if result.is_ok() {
            decode(&mut out, &t, payload, steps);
        }
        if !previous.is_empty() {
            let mut copy = HuffmanTable::new();
            copy.build_decoder(previous).unwrap();
            copy.reinit_from(&t);
            snapshot(&copy, &mut out);
            if result.is_ok() {
                decode(&mut out, &copy, payload, steps);
            }
            copy.reset();
            snapshot(&copy, &mut out);
        }
    }
    std::fs::write("answers.bin", out).unwrap();
}
