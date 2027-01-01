// Callers record only bytes that zstd-safe has made part of the Vec.
// No access to spare capacity, even when the final call is an error.
fn log_native(
    log: &mut Vec<u8>,
    streaming: bool,
    request: usize,
    start: usize,
    pos: usize,
    written: usize,
    result: Result<usize, usize>,
    output: &Vec<u8>,
) {
    log.push(u8::from(streaming));
    log.push(u8::from(result.is_ok()));
    let number = match result {
        Ok(n) | Err(n) => n,
    };
    for n in [request, output.capacity(), start, pos, written, output.len(), number] {
        log.extend_from_slice(&n.to_le_bytes());
    }
    log.extend_from_slice(&output[written..]);
}
