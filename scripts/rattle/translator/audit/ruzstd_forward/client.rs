fn take<'a>(data: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (head, tail) = data.split_at(n);
    *data = tail;
    head
}

fn count(data: &mut &[u8]) -> usize {
    u32::from_le_bytes(take(data, 4).try_into().unwrap()) as usize
}

fn main() {
    let request = std::fs::read("requests.bin").unwrap();
    let mut data = request.as_slice();
    let mut out = Vec::new();
    while !data.is_empty() {
        let n = count(&mut data);
        let count = count(&mut data);
        let mut bits = forward::BitReader::new(take(&mut data, n));
        for _ in 0..count {
            let tag = take(&mut data, 1)[0];
            let n = usize::from_le_bytes(take(&mut data, 8).try_into().unwrap());
            let (kind, v, msg) = match tag {
                0 => match bits.get_bits(n) {
                    Ok(v) => (0, v, String::new()),
                    Err(reason) => (1, 0, reason.to_string()),
                },
                1 => {
                    bits.return_bits(n);
                    (2, 0, String::new())
                }
                _ => unreachable!(),
            };
            out.push(kind);
            out.extend_from_slice(&v.to_le_bytes());
            out.extend_from_slice(&bits.bits_read().to_le_bytes());
            out.extend_from_slice(&bits.bits_left().to_le_bytes());
            out.extend_from_slice(&(msg.len() as u32).to_le_bytes());
            out.extend_from_slice(msg.as_bytes());
        }
    }
    std::fs::write("answers.bin", out).unwrap();
}
