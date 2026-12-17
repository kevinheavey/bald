{
    // Shards fill interleaved positions. The join publishes all owners
    // before any caller can read them.
    let first: Vec<_> = (0..candidates.len()).map(|_| AtomicU32::new(0)).collect();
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
            first[i as usize].store(owner, std::sync::atomic::Ordering::Relaxed);
        }
    });
    first.into_iter().map(AtomicU32::into_inner).collect::<Vec<_>>()
}
