{
    let mut first = vec![0u32; candidates.len()];
    let shared = SharedMut::new(&mut first);
    par.into_iter(0..SHARDS).for_each(|index| {
        let order = shard_order(&buckets, index);
        let mut seen = Slots::with_capacity(order.len());
        for (k, &i) in order.iter().enumerate() {
            prefetch_ahead(&seen, candidates, &order, k);
            let (hash, bytes) = candidates[i as usize];
            let owner = match seen.find(hash, |owned| owned == bytes) {
                Some(j) => j,
                None => seen.insert(hash, i, bytes),
            };
            // SAFETY: every candidate index belongs to exactly one shard.
            unsafe { shared.write(i as usize, owner) };
        }
    });
    first
}
