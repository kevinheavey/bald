// Search-only loop. The archive reader benchmark uses its real serial body.
#[inline(never)]
pub fn measure(names: &[u8], rounds: usize) -> usize {
    let mut count = 0usize;
    let mut round = 0usize;
    while round < rounds {
        let mut bytes = std::hint::black_box(names);
        while let Some(end) = bald_byte_search::find(0, bytes) {
            bytes = &bytes[end + 1..];
            count += 1;
        }
        round += 1;
    }
    count
}
