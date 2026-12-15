{
    let nnames = capacity.len();
    let mut results = UninitVec::<u32>::new(grouped.meta.len());
    results.prefault(par);
    let writer = results.writer();
    let shards: Vec<ShardOut<'link>> = par
        .into_iter(0..SHARDS)
        .map(|sh| {
            let mut tables: Vec<LongTable<'link>> = capacity.iter().map(|&n| LongTable::with_capacity(n)).collect();
            let mut sizes = vec![0u64; nnames];
            let mut aligns = vec![1u64; nnames];
            let mut writes = keep_writes.then(|| capacity.iter().map(|&n| Vec::with_capacity(n)).collect::<Vec<_>>());
            let (mut current, mut name, mut align, mut first_write) = (u32::MAX, 0usize, 1u64, 0usize);
            for group in &grouped.groups {
                let recs = &group.shards[sh];
                for (index, rec) in recs.iter().enumerate() {
                    if let Some(next) = recs.get(index + 8) {
                        tables[inputs.name[next.input as usize] as usize].prefetch(next.h);
                    }
                    if rec.input != current {
                        // A section's run: its name, alignment and the write
                        // records it may coalesce, as one per-section call.
                        current = rec.input;
                        name = inputs.name[current as usize] as usize;
                        align = inputs.align[current as usize];
                        aligns[name] = aligns[name].max(align);
                        first_write = writes.as_ref().map_or(0, |writes| writes[name].len());
                    }
                    let start = rec.in_off as usize;
                    let fragment = &inputs.data[current as usize][start..start + rec.len as usize];
                    let local = &mut sizes[name];
                    let (out, owned) = if align == 1 {
                        tables[name].get_or_insert::<false>((rec.h, rec.h2), fragment, 1, local)
                    } else {
                        tables[name].get_or_insert::<true>((rec.h, rec.h2), fragment, align, local)
                    };
                    if owned && let Some(writes) = writes.as_mut() {
                        let write = MergeWrite::new(fragment, out as u32);
                        // SAFETY: records since `first_write` come from this
                        // input section's bytes alone.
                        unsafe { write.push_coalesced(&mut writes[name], first_write) };
                    }
                    let slot = grouped.frag_start[current as usize] + rec.fragment as usize;
                    // SAFETY: each fragment is in exactly one shard's run, so
                    // this shard is its slot's only writer.
                    unsafe { writer.write(slot, dedup_result(out, owned)) };
                }
            }
            ShardOut { sizes, aligns, writes }
        })
        .collect();
    // SAFETY: every fragment's record was in one shard, which wrote its slot.
    (unsafe { results.assume_init() }, shards)
}
