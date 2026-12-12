/// Stably reorder `records` by `category` (below four), in parallel: each
/// chunk's records go to its own range of each category's run.
fn partition<const N: usize>(par: &bald_par::Par, records: &mut [[u8; N]], category: impl Fn(&[u8; N]) -> u32 + Sync) {
    use rayon::prelude::*;
    let categories: Vec<u8> = par.iter(&*records).with_min_len(CHUNK).map(|record| category(record) as u8).collect();
    if par.windows(&categories, 2).all(|pair| pair[0] <= pair[1]) {
        return;
    }
    let counts: Vec<[usize; 4]> = (par.chunks(&categories, CHUNK))
        .map(|chunk| {
            let mut counts = [0; 4];
            for &category in chunk {
                counts[usize::from(category)] += 1;
            }
            counts
        })
        .collect();
    let starts = chunk_starts(&counts);
    let mut sorted = bald_parallel_write::UninitVec::<[u8; N]>::new(records.len());
    let writer = sorted.writer();
    (par.chunks(records, CHUNK).zip(par.chunks(&categories, CHUNK)).zip(&starts)).for_each(
        |((records, categories), &start)| {
            // SAFETY: the chunks' ranges are disjoint and together cover every slot.
            scatter(records, categories, start, |slot, record| unsafe { writer.write(slot, *record) });
        },
    );
    // SAFETY: every record was written to exactly one slot.
    let sorted = unsafe { sorted.assume_init() };
    par.chunks_mut(records, CHUNK)
        .zip(par.chunks(&sorted, CHUNK))
        .for_each(|(out, sorted)| out.copy_from_slice(sorted));
}
