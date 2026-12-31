#[inline(never)]
pub fn measure(names: &[u8], rounds: usize) -> usize {
    let mut count = 0usize;
    let mut round = 0usize;
    while round < rounds {
        let batch = serial(std::hint::black_box(names), LENGTHS.len());
        std::hint::black_box(&batch);
        count += batch.len();
        round += 1;
    }
    count
}
