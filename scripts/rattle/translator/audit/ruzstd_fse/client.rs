use ruzstd::bit_io::BitReaderReversed;
use ruzstd::fse::fse_decoder::{Entry, FSEDecoder, FSETable};

fn take<'a>(source: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (head, rest) = source.split_at(n);
    *source = rest;
    head
}

fn field<'a>(source: &mut &'a [u8]) -> &'a [u8] {
    let n = u32::from_le_bytes(take(source, 4).try_into().unwrap());
    take(source, n as usize)
}

fn number(out: &mut Vec<u8>, n: usize) {
    out.extend_from_slice(&(n as u32).to_le_bytes());
}

fn text(out: &mut Vec<u8>, message: &str) {
    number(out, message.len());
    out.extend_from_slice(message.as_bytes());
}

fn entry(out: &mut Vec<u8>, e: Entry) {
    out.push(e.symbol);
    out.push(e.num_bits);
    out.extend_from_slice(&e.base_line.to_le_bytes());
}

fn table(out: &mut Vec<u8>, t: &FSETable) {
    out.push(t.accuracy_log);
    number(out, t.symbol_probabilities.len());
    for p in &t.symbol_probabilities {
        out.extend_from_slice(&p.to_le_bytes());
    }
    number(out, t.decode.len());
    for e in &t.decode {
        entry(out, *e);
    }
}

fn decode(out: &mut Vec<u8>, t: &FSETable, raw: &[u8], steps: u16) {
    let mut bits = BitReaderReversed::new(raw);
    let mut d = FSEDecoder::new(t);
    entry(out, d.state);
    match d.init_state(&mut bits) {
        Ok(()) => text(out, ""),
        Err(reason) => {
            text(out, &reason.to_string());
            entry(out, d.state);
            out.extend_from_slice(&bits.bits_remaining().to_le_bytes());
            return;
        }
    }
    for i in 0..=steps {
        if i != 0 {
            d.update_state(&mut bits);
        }
        out.push(d.decode_symbol());
        entry(out, d.state);
        out.extend_from_slice(&bits.bits_remaining().to_le_bytes());
    }
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut input = requests.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let flags = take(&mut input, 1)[0];
        let max = take(&mut input, 1)[0];
        let log = take(&mut input, 1)[0];
        let steps = u16::from_le_bytes(take(&mut input, 2).try_into().unwrap());
        let description = field(&mut input);
        let payload = field(&mut input);
        let mut t = FSETable::new(max);
        if flags & 2 != 0 {
            t.build_from_probabilities(5, &[32]).unwrap();
        }
        let result = if flags & 1 == 0 {
            t.build_decoder(description, log)
        } else {
            let mut probs = Vec::new();
            for chunk in description.chunks_exact(4) {
                probs.push(i32::from_le_bytes(chunk.try_into().unwrap()));
            }
            t.build_from_probabilities(log, &probs).map(|_| 0)
        };
        match result {
            Ok(bytes) => {
                number(&mut out, bytes);
                text(&mut out, "");
                table(&mut out, &t);
                decode(&mut out, &t, payload, steps);
            }
            Err(reason) => {
                number(&mut out, 0);
                text(&mut out, &reason.to_string());
                table(&mut out, &t);
            }
        }
        if flags & 2 != 0 {
            // Copy into a table with a different symbol limit. This limit
            // survives reinitialization. A failed rebuild can retain entries.
            let mut copy = FSETable::new(0);
            copy.build_from_probabilities(5, &[32]).unwrap();
            copy.reinit_from(&t);
            table(&mut out, &copy);
            let err = copy.build_from_probabilities(5, &[31, 1]).unwrap_err();
            text(&mut out, &err.to_string());
            table(&mut out, &copy);
            copy.reset();
            table(&mut out, &copy);
            decode(&mut out, &copy, payload, steps);
        }
    }
    std::fs::write("answers.bin", out).unwrap();
}
