//! One table of every global name among a link's extraction inputs.
//!
//! Each distinct name (identity: keyed confirm hash and length, as in every
//! name table of the link) gets a dense `NameId`, and every global row of
//! every input records its name's id. Shards split names by their route
//! hash and insert rows in (input, row) order, so ids do not depend on the
//! thread count.

use bald_input_types::GsymMeta;
use hashbrown::hash_table::{Entry, HashTable};
use rayon::prelude::*;

/// Fixed shard count: ids depend on it, never on the thread count.
pub const SHARDS: usize = 64;
const SHARD_MASK: u64 = SHARDS as u64 - 1;

#[derive(Clone, Copy)]
struct Name {
    confirm: u64,
    len: u32,
    id: u32,
}

pub struct NameTable {
    shards: Vec<HashTable<Name>>,
    /// `bases[s]` is shard `s`'s first id; `bases[SHARDS]` the name count.
    bases: [u32; SHARDS + 1],
    /// Input `i`'s rows are `rows[starts[i]..starts[i + 1]]`.
    starts: Vec<usize>,
    rows: Vec<u32>,
}

#[inline]
fn shard_of(route: u64) -> usize {
    (route & SHARD_MASK) as usize
}

/// A row as its shard's builder reads it: identity and global row index.
#[derive(Clone, Copy)]
struct Record {
    confirm: u64,
    len: u32,
    row: u32,
}

/// Disjoint writes from parallel builders.
#[derive(Clone, Copy)]
struct Out<T>(*mut T);
// SAFETY: every index is written by exactly one builder.
unsafe impl<T> Send for Out<T> {}
// SAFETY: as above; no two threads touch the same element.
unsafe impl<T> Sync for Out<T> {}

impl NameTable {
    /// Name every global row of `inputs` (one metadata slice per input).
    pub fn build(inputs: &[&[GsymMeta]]) -> Self {
        let mut starts = Vec::with_capacity(inputs.len() + 1);
        let mut total = 0usize;
        for metadata in inputs {
            starts.push(total);
            total += metadata.len();
        }
        starts.push(total);
        assert!(total < u32::MAX as usize, "too many global symbols for one name table");
        // Each input's rows per shard, then each (input, shard)'s first slot
        // in that shard's record array: inputs in order within a shard.
        let mut cursors: Vec<[u32; SHARDS]> = inputs
            .par_iter()
            .map(|metadata| {
                let mut counts = [0u32; SHARDS];
                for meta in metadata.iter() {
                    counts[shard_of(meta.h)] += 1;
                }
                counts
            })
            .collect();
        let mut sizes = [0usize; SHARDS];
        for counts in &mut cursors {
            for (shard, count) in counts.iter_mut().enumerate() {
                let at = sizes[shard];
                sizes[shard] += *count as usize;
                *count = at as u32;
            }
        }
        let mut records: Vec<Vec<Record>> = sizes
            .par_iter()
            .map(|&size| {
                let mut shard = Vec::with_capacity(size);
                // SAFETY: every slot is written by the scatter below before
                // any read; Record is plain data.
                unsafe { shard.set_len(size) };
                shard
            })
            .collect();
        let outs: Vec<Out<Record>> = records.iter_mut().map(|shard| Out(shard.as_mut_ptr())).collect();
        let outs = &outs;
        let starts_ref = &starts;
        cursors.par_iter_mut().zip(inputs.par_iter()).enumerate().for_each(|(input, (cursor, metadata))| {
            let base = starts_ref[input];
            for (row, meta) in metadata.iter().enumerate() {
                let shard = shard_of(meta.h);
                let at = cursor[shard] as usize;
                cursor[shard] += 1;
                // SAFETY: the prefix sums give each (input, shard) its own
                // range of this shard's array, within its length.
                unsafe {
                    outs[shard].0.add(at).write(Record { confirm: meta.c, len: meta.len, row: (base + row) as u32 })
                };
            }
        });
        let mut rows: Vec<u32> = vec![0u32; total];
        let out = Out(rows.as_mut_ptr());
        let built: Vec<(HashTable<Name>, u32)> = records
            .par_iter()
            .map(|records| {
                let out = out;
                let mut table: HashTable<Name> = HashTable::with_capacity(records.len() * 5 / 8 + 16);
                let mut next = 0u32;
                for record in records {
                    let id = match table.entry(
                        record.confirm,
                        |name| name.confirm == record.confirm && name.len == record.len,
                        |name| name.confirm,
                    ) {
                        Entry::Occupied(entry) => entry.get().id,
                        Entry::Vacant(entry) => {
                            let id = next;
                            next += 1;
                            entry.insert(Name { confirm: record.confirm, len: record.len, id });
                            id
                        }
                    };
                    // SAFETY: each row is routed to exactly one shard.
                    unsafe { out.0.add(record.row as usize).write(id) };
                }
                (table, next)
            })
            .collect();
        let mut bases = [0u32; SHARDS + 1];
        for (shard, (_, count)) in built.iter().enumerate() {
            bases[shard + 1] = bases[shard] + count;
        }
        let mut shards: Vec<HashTable<Name>> = built.into_iter().map(|(table, _)| table).collect();
        // Rebase from the shard records (read in order) rather than the
        // inputs' metadata, which is cold by now.
        shards.par_iter_mut().zip(records.par_iter()).enumerate().for_each(|(shard, (table, records))| {
            let out = out;
            for name in table.iter_mut() {
                name.id += bases[shard];
            }
            for record in records {
                // SAFETY: as in the build: this shard alone owns the row.
                unsafe { *out.0.add(record.row as usize) += bases[shard] };
            }
        });
        std::thread::spawn(move || drop(records));
        Self { shards, bases, starts, rows }
    }

    /// The number of distinct names.
    pub fn len(&self) -> usize {
        self.bases[SHARDS] as usize
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The id of the name with this route hash, confirm hash and length.
    #[inline]
    pub fn find(&self, route: u64, confirm: u64, len: u32) -> Option<u32> {
        self.shards[shard_of(route)]
            .find(confirm, |name| name.confirm == confirm && name.len == len)
            .map(|name| name.id)
    }

    /// Input `input`'s row ids, parallel to the metadata it was built from.
    #[inline]
    pub fn rows(&self, input: usize) -> &[u32] {
        &self.rows[self.starts[input]..self.starts[input + 1]]
    }

    /// The shard a name id belongs to: ids are dense per shard.
    #[inline]
    pub fn shard_of_id(&self, id: u32) -> usize {
        self.bases.partition_point(|&base| base <= id) - 1
    }
}

#[cfg(test)]
mod tests;
