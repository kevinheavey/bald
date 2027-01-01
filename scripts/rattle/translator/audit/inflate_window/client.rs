fn take<'a>(input: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (bytes, rest) = input.split_at(n);
    *input = rest;
    bytes
}

fn count(input: &mut &[u8]) -> usize {
    u32::from_le_bytes(take(input, 4).try_into().unwrap()) as usize
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut answers = Vec::new();
    while !input.is_empty() {
        let size = count(&mut input);
        let have = count(&mut input);
        let next = count(&mut input);
        let seed = count(&mut input);
        let pad = count(&mut input);
        let n = count(&mut input);
        let area = take(&mut input, size + pad).to_vec();
        let mut steps = Vec::new();
        for _ in 0..n {
            let op = take(&mut input, 1)[0];
            let align = take(&mut input, 1)[0];
            let len = count(&mut input);
            steps.push((op, align, take(&mut input, len)));
        }
        inflate_window::exercise(area, size, have, next, seed as u32, &steps, &mut answers);
    }
    std::fs::write("answers.bin", answers).unwrap();
}
