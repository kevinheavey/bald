/// Append runs in order, copying them into their reserved ranges in
/// parallel (on `pool` when given): a segment of the extraction drain can
/// queue hundreds of thousands of references.
pub fn append_runs<'r, T: Copy + Send + Sync + 'r>(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    out: &mut std::vec::Vec<T>,
    runs: impl Iterator<Item = &'r [T]>,
) {
    let runs: Vec<&[T]> = runs.filter(|run| !run.is_empty()).collect();
    let total: usize = runs.iter().map(|run| run.len()).sum();
    if total < PARALLEL_APPEND {
        for run in runs {
            out.extend_from_slice(run);
        }
        return;
    }
    let start = out.len();
    out.reserve(total);
    let spare = &mut out.spare_capacity_mut()[..total];
    let mut pieces = Vec::with_capacity(runs.len());
    let mut rest = spare;
    for run in &runs {
        let (piece, tail) = rest.split_at_mut(run.len());
        pieces.push((piece, *run));
        rest = tail;
    }
    let write = |par: &bald_par::Par| {
        #[cfg_attr(kani, allow(unused_imports, reason = "the bounded scheduler returns a serial iterator"))]
        use rayon::prelude::*;
        par.into_iter(pieces).for_each(|(piece, run)| {
            for (slot, &value) in piece.iter_mut().zip(run) {
                slot.write(value);
            }
        });
    };
    match pool {
        Some(pool) => par.install_in(pool, write),
        None => write(par),
    }
    // SAFETY: the pieces partition the first `total` spare slots, and every
    // slot of each piece was written from its equally long run.
    unsafe { out.set_len(start + total) };
}
