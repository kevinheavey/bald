#[inline]
pub fn collect_global_records<'link, T, F, P>(
    par: &bald_par::Par,
    (globals, values): (&mut [Global<'link>], &mut [bald_input_types::SymbolValue]),
    swept: &[u64],
    symbols_per_task: usize,
    resolve: F,
    prefetch: P,
) -> Result<Vec<Option<T>>>
where
    T: Send,
    F: Fn(usize, (&mut Global<'link>, &mut bald_input_types::SymbolValue)) -> Result<Option<T>> + Sync,
    P: Fn(&Global<'link>, PrefetchStage) + Sync,
{
    const FARTHEST: usize = 24;
    const FAR: usize = 16;
    const NEAR: usize = 8;
    let run = symbols_per_task.max(MINIMUM_RECORD_RUN);
    let err = bald_par::Mutex::new(None);
    let mut records = UninitVec::<Option<T>>::new(globals.len());
    let out = records.writer();
    let ahead_on = prefetch_ahead();
    // A global the GC sweep left in a dropped section (`gc_dead_globals`) is
    // a section definition whose value stays zero and which has no record:
    // neither its record nor its definition is read.
    let swept = |index: usize| swept.get(index / 64).is_some_and(|word| word & (1 << (index % 64)) != 0);
    let prefetch = |index: usize, global: &Global<'link>, stage| {
        if !swept(index) {
            prefetch(global, stage);
        }
    };
    let chunks = par.chunks_mut(globals, run).zip(par.chunks_mut(values, run));
    chunks.enumerate().for_each(|(chunk_index, (chunk, values))| {
        let base = chunk_index * run;
        if ahead_on {
            for (index, global) in chunk.iter().enumerate().take(FARTHEST) {
                prefetch(base + index, global, PrefetchStage::Object);
            }
            for (index, global) in chunk.iter().enumerate().take(FAR) {
                prefetch(base + index, global, PrefetchStage::Symbol);
            }
            for (index, global) in chunk.iter().enumerate().take(NEAR) {
                prefetch(base + index, global, PrefetchStage::Placement);
            }
        }
        for index in 0..chunk.len() {
            if ahead_on {
                if let Some(ahead) = chunk.get(index + FARTHEST) {
                    prefetch(base + index + FARTHEST, ahead, PrefetchStage::Object);
                }
                if let Some(ahead) = chunk.get(index + FAR) {
                    prefetch(base + index + FAR, ahead, PrefetchStage::Symbol);
                }
                if let Some(ahead) = chunk.get(index + NEAR) {
                    prefetch(base + index + NEAR, ahead, PrefetchStage::Placement);
                }
            }
            if swept(base + index) {
                // SAFETY: chunks partition the globals, so each index is
                // written exactly once.
                unsafe { out.write(base + index, None) };
                continue;
            }
            let record = match resolve(base + index, (&mut chunk[index], &mut values[index])) {
                Ok(record) => record,
                Err(e) => {
                    err.with(|slot| *slot = Some(e));
                    None
                }
            };
            // SAFETY: chunks partition the globals, so each index is
            // written exactly once.
            unsafe { out.write(base + index, record) };
        }
    });
    // SAFETY: every slot was written above.
    let records = unsafe { records.assume_init() };
    let error = err.into_inner();
    if let Some(e) = error {
        return Err(e);
    }
    Ok(records)
}
