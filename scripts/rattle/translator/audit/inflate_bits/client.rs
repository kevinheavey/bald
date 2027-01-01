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
        let len = count(&mut input);
        let start = count(&mut input);
        let first = count(&mut input);
        let codes = count(&mut input);
        let n = count(&mut input);
        let bytes = take(&mut input, len);
        let widths = take(&mut input, codes);
        let mut steps = Vec::new();
        for _ in 0..n {
            let op = take(&mut input, 1)[0];
            let arg = count(&mut input);
            let value = u64::from_le_bytes(take(&mut input, 8).try_into().unwrap());
            steps.push((op, arg, value));
        }
        inflate_bits::exercise(bytes, start, first, widths, &steps, &mut answers);
    }
    std::fs::write("answers.bin", answers).unwrap();
}
