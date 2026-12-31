// Appended unchanged to the decoder and to the reference implementation.
// On the target host there is no safe PrefixComponent constructor.
fn field(out: &mut Vec<u8>, name: &OsStr) {
    let bytes = name.as_encoded_bytes();
    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(bytes);
}

fn main() {
    use std::io::Write;
    let path = std::env::args().nth(1).unwrap();
    let input = std::fs::read(path.as_str()).unwrap();
    let mut remaining = input.as_slice();
    let mut output = Vec::new();
    while !remaining.is_empty() {
        let n = u32::from_le_bytes(remaining[..4].try_into().unwrap()) as usize;
        let raw = OsStr::from_bytes(&remaining[4..n + 4]);
        remaining = &remaining[n + 4..];
        match decode(raw) {
            None => output.push(0),
            Some(Prefix::Disk(c)) => output.extend_from_slice(&[1, c]),
            Some(Prefix::VerbatimDisk(c)) => output.extend_from_slice(&[2, c]),
            Some(Prefix::Verbatim(name)) => {
                output.push(3);
                field(&mut output, name);
            }
            Some(Prefix::DeviceNS(name)) => {
                output.push(4);
                field(&mut output, name);
            }
            Some(Prefix::UNC(server, share)) => {
                output.push(5);
                field(&mut output, server);
                field(&mut output, share);
            }
            Some(Prefix::VerbatimUNC(server, share)) => {
                output.push(6);
                field(&mut output, server);
                field(&mut output, share);
            }
        }
    }
    std::io::stdout().write_all(&output).unwrap();
}
