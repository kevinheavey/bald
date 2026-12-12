impl ExactIndex {
    /// Index the exact patterns of `lists`, each a node and its patterns, in
    /// order; a name's first entry owns it. `spelling` recovers an entry's name.
    pub fn build<'a>(lists: &[(u32, &'a [Pattern])], spelling: impl Fn(&Entry) -> &'a [u8] + Sync) -> Self {
        let total: usize = lists.iter().map(|(_, patterns)| patterns.len()).sum();
        let shards = if total >= PARALLEL_ITEMS { SHARDS } else { 1 };
        // Each part hashes its share of the patterns into per-shard buckets,
        // in order; each shard then takes its buckets part by part, so the
        // first node still owns a repeated name.
        let part = total.div_ceil(SHARDS).max(1);
        type Buckets = (usize, Vec<Vec<(u64, u32, u32)>>);
        let mut buckets: Vec<Buckets> = (0..total.div_ceil(part)).map(|_| (0, Vec::new())).collect();
        let bucket = |start: usize, out: &mut [Buckets]| {
            for (offset, (longest, buckets)) in out.iter_mut().enumerate() {
                let (mut first, mut left) = ((start + offset) * part, part);
                *buckets = (0..shards).map(|_| Vec::with_capacity(part / shards + part / (4 * shards))).collect();
                for (list, (_, patterns)) in lists.iter().enumerate() {
                    let skip = first.min(patterns.len());
                    let (taken, rest) = ((patterns.len() - skip).min(left), first - skip);
                    for (index, pattern) in patterns.iter().enumerate().skip(skip).take(taken) {
                        let Some(name) = pattern.exact_name() else { continue };
                        let key = hash(name);
                        buckets[shard(key, shards)].push((key, list as u32, index as u32));
                        *longest = (*longest).max(name.len());
                    }
                    (first, left) = (rest, left - taken);
                }
            }
        };
        if shards == 1 {
            bucket(0, &mut buckets)
        } else {
            fill_parallel(&mut buckets, bucket)
        }
        let longest = buckets.iter().map(|(longest, _)| *longest).max().unwrap_or(0);
        let build_shard = |which: usize| {
            let mut table = HashTable::with_capacity(buckets.iter().map(|(_, lists)| lists[which].len()).sum());
            for &(key, list, pattern) in buckets.iter().flat_map(|(_, lists)| &lists[which]) {
                let node = lists[list as usize].0;
                let entry = Entry { node, pattern, owner: node };
                let name = spelling(&entry);
                if table.find(key, |other| spelling(other) == name).is_none() {
                    table.insert_unique(key, entry, |entry| hash(spelling(entry)));
                }
            }
            table
        };
        let mut tables: Vec<HashTable<Entry>> = (0..shards).map(|_| HashTable::new()).collect();
        let build = |start: usize, out: &mut [HashTable<Entry>]| {
            for (offset, table) in out.iter_mut().enumerate() {
                *table = build_shard(start + offset);
            }
        };
        if shards == 1 {
            build(0, &mut tables)
        } else {
            fill_parallel(&mut tables, build)
        }
        ExactIndex { shards: tables.into(), longest }
    }

    /// The node that owns `name`, if the index lists it.
    pub fn get<'a>(&self, name: &[u8], spelling: impl Fn(&Entry) -> &'a [u8]) -> Option<usize> {
        if name.len() > self.longest {
            return None;
        }
        let key = hash(name);
        let table = &self.shards[shard(key, self.shards.len())];
        let entry = table.find(key, |entry| spelling(entry) == name)?;
        Some(entry.owner as usize)
    }
}
