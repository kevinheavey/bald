// Initialize all bytes, including spare ring capacity. Multiple sequence
// sections can share one window, dictionary and repeat-offset history.
fn word(input: &mut &[u8]) -> u32 {
    let (bytes, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(bytes.try_into().unwrap())
}

fn field(input: &mut &[u8], len: usize) -> Vec<u8> {
    let (bytes, rest) = input.split_at(len);
    *input = rest;
    bytes.to_vec()
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut answers = Vec::new();
    while !input.is_empty() {
        let cap = word(&mut input) as usize;
        let head = word(&mut input) as usize;
        let tail = word(&mut input) as usize;
        let dictionary = word(&mut input) as usize;
        let count = u64::from_le_bytes(input[..8].try_into().unwrap());
        input = &input[8..];
        let window = word(&mut input) as usize;
        let batches = word(&mut input);
        let offsets = [word(&mut input), word(&mut input), word(&mut input)];
        let bytes = field(&mut input, cap);
        let dict = field(&mut input, dictionary);
        let mut blocks = Vec::new();
        for _ in 0..batches {
            let n = word(&mut input) as usize;
            let k = word(&mut input);
            let literals = field(&mut input, n);
            let mut sequences = Vec::new();
            for _ in 0..k {
                sequences.push((word(&mut input), word(&mut input), word(&mut input)));
            }
            blocks.push((literals, sequences));
        }
        ruzstd::run_sections(bytes, head, tail, dict, count, window, offsets, blocks, &mut answers);
    }
    std::fs::write("answers.bin", answers).unwrap();
}
