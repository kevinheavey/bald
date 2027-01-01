use ruzstd::blocks::sequence_section::{ModeType, Sequence, SequencesHeader};
use ruzstd::decoding::scratch::FSEScratch;
use ruzstd::decoding::sequence_section_decoder::decode_sequences;
use ruzstd::fse::fse_decoder::{Entry, FSETable};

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

fn mode(m: ModeType) -> u8 {
    match m {
        ModeType::Predefined => 0,
        ModeType::RLE => 1,
        ModeType::FSECompressed => 2,
        ModeType::Repeat => 3,
    }
}

fn state(out: &mut Vec<u8>, scratch: &FSEScratch, target: &[Sequence]) {
    for (rle, t) in [
        (scratch.ll_rle, &scratch.literal_lengths),
        (scratch.of_rle, &scratch.offsets),
        (scratch.ml_rle, &scratch.match_lengths),
    ] {
        out.push(rle.unwrap_or(255));
        table(out, t);
    }
    number(out, target.len());
    for seq in target {
        out.extend_from_slice(&seq.ll.to_le_bytes());
        out.extend_from_slice(&seq.ml.to_le_bytes());
        out.extend_from_slice(&seq.of.to_le_bytes());
    }
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut input = requests.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let mut section = SequencesHeader::new();
        let mut scratch = FSEScratch::new();
        let mut decoded = vec![Sequence { ll: 777, ml: 888, of: 999 }];
        let n = u16::from_le_bytes(take(&mut input, 2).try_into().unwrap());
        for _ in 0..n {
            let op = take(&mut input, 1)[0];
            let header = field(&mut input);
            let payload = field(&mut input);
            let parsed = section.parse_from_header(header);
            let (read, message) = match &parsed {
                Ok(n) => (*n, String::new()),
                Err(e) => (0, format!("{e:?}")),
            };
            out.push(read);
            text(&mut out, &message);
            out.extend_from_slice(&section.num_sequences.to_le_bytes());
            out.push(match section.modes {
                None => 255,
                Some(m) => mode(m.ll_mode()) << 6 | mode(m.of_mode()) << 4 | mode(m.ml_mode()) << 2,
            });
            if op != 0 && parsed.is_ok() {
                if op == 2 {
                    section.modes = None;
                }
                if op == 3 {
                    let mut copy = FSEScratch::new();
                    copy.reinit_from(&scratch);
                    scratch = copy;
                }
                let result = decode_sequences(&section, payload, &mut scratch, &mut decoded);
                match result {
                    Ok(()) => text(&mut out, ""),
                    Err(e) => text(&mut out, &format!("{e:?}")),
                }
                state(&mut out, &scratch, &decoded);
            }
        }
    }
    std::fs::write("answers.bin", out).unwrap();
}
