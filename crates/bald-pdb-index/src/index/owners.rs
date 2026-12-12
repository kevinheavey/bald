{
    let mut first = vec![0u32; candidates.len()];
    let shared = SharedMut::new(&mut first);
    par.into_iter(0..SHARDS).for_each(|index| {
        let mut seen: HashTable<u32> = HashTable::new();
        visit_shard(&buckets, index, |i| {
            let (hash, bytes) = candidates[i as usize];
            let owner = match seen.find(hash, |&j| candidates[j as usize].1 == bytes) {
                Some(&j) => j,
                None => *seen.insert_unique(hash, i, |&j| candidates[j as usize].0).get(),
            };
            // SAFETY: every candidate index belongs to exactly one shard.
            unsafe { shared.write(i as usize, owner) };
        });
    });
    first
}
