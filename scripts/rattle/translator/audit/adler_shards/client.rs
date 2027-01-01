// Requests group several trailer checks over the same bytes. Mode 0
// computes every sum, mode 1 models a failed piece, mode 2 supplies
// the ordered checksums explicitly.
fn number(input: &mut &[u8]) -> usize {
    let (word, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(word.try_into().unwrap()) as usize
}

fn main() {
    let input = std::fs::read("requests.bin").unwrap();
    let mut raw = input.as_slice();
    let mut answers = Vec::new();
    while !raw.is_empty() {
        let size = number(&mut raw);
        let count = number(&mut raw);
        let (bytes, rest) = raw.split_at(size);
        raw = rest;
        for _ in 0..count {
            let op = raw[0];
            let trailer: &[u8; 4] = raw[1..5].try_into().unwrap();
            raw = &raw[5..];
            let answer = match op {
                0 => combine::checked(bytes.to_vec(), trailer),
                1 => combine::finish(None, bytes.to_vec(), trailer),
                2 => {
                    let mut sums = Vec::new();
                    for _ in 0..number(&mut raw) {
                        sums.push(number(&mut raw) as u32);
                    }
                    combine::finish(Some(sums), bytes.to_vec(), trailer)
                }
                _ => panic!("invalid test mode"),
            };
            match answer {
                Some(out) => {
                    assert_eq!(out.as_slice(), bytes);
                    answers.push(1);
                }
                None => answers.push(0),
            }
        }
    }
    std::fs::write("answers.bin", answers).unwrap();
}
