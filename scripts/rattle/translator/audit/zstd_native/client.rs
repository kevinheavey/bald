// All native results are data. This executable links neither native
// decoder and calls only the checked selection and streaming logic.
fn number(input: &mut &[u8]) -> usize {
    let (value, tail) = input.split_at(8);
    *input = tail;
    usize::from_le_bytes(value.try_into().unwrap())
}

fn byte(input: &mut &[u8]) -> u8 {
    let (first, tail) = input.split_first().unwrap();
    *input = tail;
    *first
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = data.as_slice();
    let mut response = Vec::new();
    while !input.is_empty() {
        let size = number(&mut input);
        let n = number(&mut input);
        let written = number(&mut input);
        let cap = number(&mut input);
        let ok = byte(&mut input);
        let bulk = number(&mut input);
        let count = number(&mut input);
        let mut rows = Vec::new();
        for _ in 0..count {
            let capacity = number(&mut input);
            let pos = number(&mut input);
            let made = number(&mut input);
            rows.push((capacity, pos, made, byte(&mut input)));
        }
        let answer = (ok == 1).then_some(bulk);
        response.push(flow::window_log_max() as u8);
        response.push(flow::native(size, n));
        response.push(u8::from(flow::direct(size, n)));
        response.extend_from_slice(&flow::reserve(size, written, cap).to_le_bytes());
        let (code, pos, made, i) = flow::streaming(size, n, &rows);
        response.push(code);
        response.extend_from_slice(&pos.to_le_bytes());
        response.extend_from_slice(&made.to_le_bytes());
        response.extend_from_slice(&i.to_le_bytes());
        response.push(flow::path(size as u64, n, answer, &rows));
    }
    std::fs::write("answers.bin", response).unwrap();
}
