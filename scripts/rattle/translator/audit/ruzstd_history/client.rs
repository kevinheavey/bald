// Every fixture includes the allocation's spare bytes. Compare the entire
// allocation, logical tail, total output counter, error fields and display.
fn word(input: &mut &[u8]) -> usize {
    let (bytes, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut answers = Vec::new();
    while !input.is_empty() {
        let cap = word(&mut input);
        let head = word(&mut input);
        let tail = word(&mut input);
        let dictionary = word(&mut input);
        let count = u64::from_le_bytes(input[..8].try_into().unwrap());
        input = &input[8..];
        let window = word(&mut input);
        let n = word(&mut input);
        let (bytes, rest) = input.split_at(cap);
        let (dict, rest) = rest.split_at(dictionary);
        input = rest;
        let mut steps = Vec::new();
        for _ in 0..n {
            let op = input[0];
            input = &input[1..];
            let arg = word(&mut input);
            steps.push((op, arg, word(&mut input)));
        }
        history::exercise(bytes.to_vec(), head, tail, dict.to_vec(), count, window, &steps, &mut answers);
    }
    std::fs::write("answers.bin", answers).unwrap();
}
