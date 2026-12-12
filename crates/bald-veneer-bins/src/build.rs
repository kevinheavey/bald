pub struct Bins {
    /// Each planned output section's first bin and bin count.
    runs: Vec<(usize, usize)>,
    /// Rank of each output section in `runs`.
    ranks: Vec<u32>,
    /// `order[bounds[b]..bounds[b + 1]]` are bin `b`'s calls in call order.
    bounds: Vec<usize>,
    order: Vec<Binned>,
}

impl Bins {
    #[must_use]
    /// `by_file` indexes each file's calls within it; `branch_bases[file]`
    /// is the file's first index among all branches.
    pub fn new(
        par: &bald_par::Par,
        by_file: &[Vec<Call>],
        branch_bases: &[usize],
        outputs: &[OutputSectionId],
        outsecs: &[OutputSection],
    ) -> Self {
        let mut ranks = vec![u32::MAX; outsecs.len()];
        let mut runs = Vec::with_capacity(outputs.len());
        let mut bins = 0usize;
        for (rank, output) in outputs.iter().enumerate() {
            ranks[output.index()] = rank as u32;
            let count = (outsecs[*output].size >> SHIFT) as usize + 1;
            runs.push((bins, count));
            bins += count;
        }
        let bin = |call: &Call| {
            let (first, count) = runs[ranks[call.out_sec.index()] as usize];
            let offset = call.site.wrapping_sub(outsecs[call.out_sec].addr);
            first + ((offset >> SHIFT) as usize).min(count - 1)
        };
        let mut bases = Vec::with_capacity(by_file.len() + 1);
        let mut total = 0;
        for calls in by_file {
            bases.push(total);
            total += calls.len();
        }
        bases.push(total);
        let size = total.div_ceil(rayon::current_num_threads()).max(1 << 16);
        let chunks = call_chunks(&bases, size);
        let histograms: Vec<Vec<usize>> = par
            .iter(&chunks)
            .map(|files| {
                let mut histogram = vec![0usize; bins];
                for call in by_file[files.clone()].iter().flatten() {
                    histogram[bin(call)] += 1;
                }
                histogram
            })
            .collect();
        let mut bounds = Vec::with_capacity(bins + 1);
        let mut cursors = vec![vec![0usize; bins]; histograms.len()];
        let mut at = 0usize;
        for b in 0..bins {
            bounds.push(at);
            for (cursor, histogram) in cursors.iter_mut().zip(&histograms) {
                cursor[b] = at;
                at += histogram[b];
            }
        }
        bounds.push(at);
        let kept = at;
        let mut order: Vec<Binned> = Vec::with_capacity(kept);
        let out = bald_parallel_write::SharedInit::new(&mut order.spare_capacity_mut()[..kept]);
        par.iter(&chunks).zip(cursors).for_each(|(files, mut cursor)| {
            let calls = (by_file[files.clone()].iter().zip(&branch_bases[files.clone()]))
                .flat_map(|(calls, &base)| calls.iter().map(move |call| (call, base as u32)));
            for (call, base) in calls {
                let slot = &mut cursor[bin(call)];
                let binned = Binned { site: call.site, target: call.target, index: call.index + base };
                // SAFETY: each chunk owns its cursor ranges, which
                // partition `order`.
                unsafe { out.write(*slot, binned) };
                *slot += 1;
            }
        });
        // SAFETY: the cursor ranges cover every slot, each written once.
        unsafe { order.set_len(kept) };
        Self { runs, ranks, bounds, order }
    }
}
