/// A group's definitions in `bucket`.
fn bucket_of((offsets, lists): &GroupDefinitions, bucket: usize) -> &[(u64, u32, u32)] {
    &lists[offsets[bucket] as usize..offsets[bucket + 1] as usize]
}

struct Bucket {
    /// Indices into `entries`, hashed by confirm: probes walk 4-byte slots,
    /// not whole entries.
    table: hashbrown::HashTable<u32>,
    /// The bucket's names in insertion order.
    entries: Vec<Entry>,
    definers: Vec<Vec<u32>>,
}

/// A name as the map finds it: bucket and entry.
#[derive(Clone, Copy)]
struct Name<'m> {
    entry: &'m Entry,
    definers: &'m [u32],
}

struct Map {
    buckets: Vec<Bucket>,
}

impl Map {
    #[inline]
    fn find(&self, hash: u64, confirm: u64, len: usize) -> Option<Name<'_>> {
        let bucket = &self.buckets[hash as usize & (self.buckets.len() - 1)];
        let entries = &bucket.entries;
        let &index = bucket.table.find(confirm, |&i| {
            // SAFETY: the table holds indices of `entries` alone.
            let e = unsafe { entries.get_unchecked(i as usize) };
            e.confirm == confirm && e.len as usize == len
        })?;
        // SAFETY: as above.
        let entry = unsafe { entries.get_unchecked(index as usize) };
        Some(self.name(entry))
    }

    #[inline]
    fn name<'m>(&'m self, entry: &'m Entry) -> Name<'m> {
        let bucket = &self.buckets[entry.bucket as usize];
        let definers = if entry.definers == NONE { &[][..] } else { &bucket.definers[entry.definers as usize] };
        Name { entry, definers }
    }
}
