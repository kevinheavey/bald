fn take<'a>(input: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (value, rest) = input.split_at(n);
    *input = rest;
    value
}

fn count(input: &mut &[u8]) -> usize {
    u32::from_le_bytes(take(input, 4).try_into().unwrap()) as usize
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut answers = Vec::new();
    while !input.is_empty() {
        let capacity = count(&mut input);
        let filled = count(&mut input);
        let size = count(&mut input);
        let pad = count(&mut input);
        let n = count(&mut input);
        let bytes = take(&mut input, capacity);
        let window = take(&mut input, size + 64);
        let mut steps = Vec::new();
        for _ in 0..n {
            let op = take(&mut input, 1)[0];
            let width = take(&mut input, 1)[0];
            steps.push((op, width, count(&mut input), count(&mut input)));
        }
        inflate_writer::exercise(bytes.to_vec(), filled, window.to_vec(), pad, &steps, &mut answers);
    }
    std::fs::write("answers.bin", answers).unwrap();
}
