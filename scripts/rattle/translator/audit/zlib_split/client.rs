fn take<'a>(input: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (first, tail) = input.split_at(n);
    *input = tail;
    first
}

fn word(input: &mut &[u8]) -> u32 {
    u32::from_le_bytes(take(input, 4).try_into().unwrap())
}

fn parts(out: &mut Vec<u8>, pieces: Vec<&[u8]>) {
    out.push(1);
    out.extend_from_slice(&(pieces.len() as u32).to_le_bytes());
    for x in pieces {
        out.extend_from_slice(&(x.len() as u32).to_le_bytes());
        out.extend_from_slice(x);
    }
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut out = Vec::new();
    while !input.is_empty() {
        let op = word(&mut input);
        let workers = word(&mut input) as usize;
        let size = u64::from_le_bytes(take(&mut input, 8).try_into().unwrap());
        let len = word(&mut input) as usize;
        let count = word(&mut input);
        let mut hints = Vec::new();
        for _ in 0..count {
            hints.push(word(&mut input));
        }
        let bytes = take(&mut input, len);
        match op {
            0 => out.push(zparts::confirms(bytes, size as usize) as u8),
            1 => {
                let size = size as usize;
                assert!(size > 0 && size <= 1 << 32);
                match zparts::split(size, bytes, &hints) {
                    Some(pieces) => parts(&mut out, pieces),
                    None => out.push(0),
                }
            }
            2 => match zparts::plan(size, bytes, workers, &hints) {
                Some((pieces, trailer)) => {
                    parts(&mut out, pieces);
                    out.extend_from_slice(trailer);
                }
                None => out.push(0),
            },
            3 => match member::sharded(size, bytes, workers, &hints) {
                Some(data) => {
                    out.push(1);
                    out.extend_from_slice(&data);
                }
                None => out.push(0),
            },
            _ => panic!("unexpected request"),
        }
    }
    std::fs::write("answers.bin", out).unwrap();
}
