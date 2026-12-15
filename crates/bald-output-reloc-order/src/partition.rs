/// Stably reorder `records` by `category`, in parallel: each
/// chunk's records go to its own range of each category's run.
fn partition<const N: usize>(
    par: &bald_par::Par,
    records: &mut [[u8; N]],
    category: impl Fn(&[u8; N]) -> Category + Sync,
) {
    use rayon::prelude::*;
    let categories: Vec<Category> = par.iter(&*records).with_min_len(CHUNK).map(&category).collect();
    if par.windows(&categories, 2).all(|pair| pair[0] <= pair[1]) {
        return;
    }
    let counts: Vec<[usize; 4]> = (par.chunks(&categories, CHUNK))
        .map(|chunk| {
            // Long runs of relative relocations would serialize every increment
            // on the same counter. Count even and odd positions independently.
            let mut even = [0; 4];
            let mut odd = [0; 4];
            let (pairs, tail) = chunk.as_chunks::<2>();
            for &[a, b] in pairs {
                even[a as usize] += 1;
                odd[b as usize] += 1;
            }
            if let Some(&last) = tail.first() {
                even[last as usize] += 1;
            }
            std::array::from_fn(|i| even[i] + odd[i])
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
