fn take<'a>(input: &mut &'a [u8], size: usize) -> &'a [u8] {
    let (prefix, tail) = input.split_at(size);
    *input = tail;
    prefix
}

fn count(input: &mut &[u8]) -> usize {
    u32::from_le_bytes(take(input, 4).try_into().unwrap()) as usize
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut answers = Vec::new();
    while !input.is_empty() {
        let bytes = count(&mut input);
        let codes = count(&mut input);
        let ops = count(&mut input);
        let source = take(&mut input, bytes);
        let widths = take(&mut input, codes);
        let steps = take(&mut input, ops * 4);
        reverse::exercise(source, widths, steps, &mut answers);
    }
    std::fs::write("answers.bin", answers).unwrap();
}
