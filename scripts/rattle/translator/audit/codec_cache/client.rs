// The unmodified word reader and decoder live alongside the checked
// reconstruction. The Rust control executes only the original.
mod store {
@UNPACK@
}

#[inline(never)]
fn original(source: &[u8], record: &[u8], minimum: usize) -> Option<Vec<u8>> {
    store::unpack(source, record, minimum)
}

fn number(src: &mut &[u8]) -> usize {
    let (field, rest) = src.split_at(8);
    *src = rest;
    usize::from_le_bytes(field.try_into().unwrap())
}

fn bytes<'a>(src: &mut &'a [u8]) -> &'a [u8] {
    let n = number(src);
    let (field, rest) = src.split_at(n);
    *src = rest;
    field
}

fn blob(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&data.len().to_le_bytes());
    out.extend_from_slice(data);
}

@CHECK@

fn main() {
    let input = std::fs::read("requests.bin").unwrap();
    let mut src = input.as_slice();
    let mut out = Vec::new();
    while !src.is_empty() {
        let mode = src[0];
        src = &src[1..];
        let minimum = number(&mut src);
        let record = bytes(&mut src);
@INSPECT@
        let source = bytes(&mut src);
        let actual = original(source, record, minimum);
        if let Some(data) = &actual {
            out.push(1);
            blob(&mut out, data);
        } else {
            out.push(0);
        }
@COMPARE@
    }
    std::fs::write("answers.bin", out).unwrap();
}
