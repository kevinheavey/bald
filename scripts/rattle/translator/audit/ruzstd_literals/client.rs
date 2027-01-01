use ruzstd::blocks::literals_section::{LiteralsSection, LiteralsSectionType};
use ruzstd::decoding::{literals_section_decoder::decode_literals, scratch::HuffmanScratch};
use ruzstd::huff0::snapshot;

fn take<'a>(input: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (head, rest) = input.split_at(n);
    *input = rest;
    head
}

fn field<'a>(input: &mut &'a [u8]) -> &'a [u8] {
    let n = u32::from_le_bytes(take(input, 4).try_into().unwrap());
    take(input, n as usize)
}

fn write_field(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(data);
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut input = requests.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let mut header = LiteralsSection::new();
        let mut scratch = HuffmanScratch::new();
        let n = u16::from_le_bytes(take(&mut input, 2).try_into().unwrap());
        for _ in 0..n {
            let mode = take(&mut input, 1)[0];
            let raw = field(&mut input);
            let source = field(&mut input);
            let mut target = field(&mut input).to_vec();
            let needed = if raw.is_empty() {
                0
            } else {
                header.header_bytes_needed(raw[0]).unwrap()
            };
            let parsed = header.parse_from_header(raw);
            let (used, error) = match &parsed {
                Ok(used) => (*used, String::new()),
                Err(e) => (0, format!("{e:?}")),
            };
            out.push(needed);
            out.push(used);
            write_field(&mut out, error.as_bytes());
            out.push(match header.ls_type {
                LiteralsSectionType::Raw => 0,
                LiteralsSectionType::RLE => 1,
                LiteralsSectionType::Compressed => 2,
                LiteralsSectionType::Treeless => 3,
            });
            out.extend_from_slice(&header.regenerated_size.to_le_bytes());
            out.extend_from_slice(&header.compressed_size.unwrap_or(u32::MAX).to_le_bytes());
            out.push(header.num_streams.unwrap_or(0));

            if mode != 0 && parsed.is_ok() {
                // Two explicit invalid caller inputs exercise the Option errors.
                if mode == 2 {
                    header.compressed_size = None;
                }
                if mode == 3 {
                    header.num_streams = None;
                }
                let result = decode_literals(&header, &mut scratch, source, &mut target);
                let (used, error) = match result {
                    Ok(n) => (n, String::new()),
                    Err(e) => (0, format!("{e:?}")),
                };
                out.extend_from_slice(&used.to_le_bytes());
                write_field(&mut out, error.as_bytes());
                write_field(&mut out, &target);
                snapshot(&scratch.table, &mut out);
            }
        }
    }
    std::fs::write("answers.bin", out).unwrap();
}
