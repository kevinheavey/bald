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
    /// Shard `s` owns ids `bases[s]..bases[s + 1]`, the first `counts[s]`
    /// of them used: a base is fixed before the shard is built (by its row
    /// count), so ids are final when assigned.
    bases: [u32; SHARDS + 1],
    counts: [u32; SHARDS],
    /// Input `i`'s rows are `rows[starts[i]..starts[i + 1]]`.
    starts: Vec<usize>,
    rows: Vec<u32>,
}

#[inline]
fn shard_of(route: u64) -> usize {
    (route & SHARD_MASK) as usize
}

/// A row as its shard's builder reads it: identity, the caller's tag above
/// a 24-bit name length, and the global row index.
#[derive(Clone, Copy)]
struct Record {
    confirm: u64,
    len_tag: u32,
    row: u32,
}

const LEN_BITS: u32 = 24;
const LEN_MASK: u32 = (1 << LEN_BITS) - 1;

/// One row as a shard builder's visitor sees it.
#[derive(Clone, Copy)]
pub struct Row {
    /// The input and its row index.
    pub input: usize,
    pub row: usize,
    /// The name's id within its shard (`NameTable::id` makes it global).
    pub local: u32,
    /// This row is the name's first.
    pub new: bool,
    pub confirm: u64,
    pub len: u32,
    /// The tag the caller gave this row.
    pub tag: u8,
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
        Self::build_with(inputs, |_, _, _| 0, |_| (), |_, _| {}).0
    }

    /// [`Self::build`], visiting each row in its shard's (input, row) order
    /// with that shard's state: `init(shard)` makes it, `tag(input, row,
    /// meta)` labels each row for the visitor. A shard's local ids follow first
    /// occurrence, so states indexed by local id concatenate, in shard
    /// order, into states indexed by global id.
    pub fn build_with<S: Send>(
        inputs: &[&[GsymMeta]],
        tag: impl Fn(usize, usize, &GsymMeta) -> u8 + Sync,
        init: impl Fn(usize) -> S + Sync,
        visit: impl Fn(&mut S, &Row) + Sync,
    ) -> (Self, Vec<S>) {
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
                let len_tag = meta.len.min(LEN_MASK) | u32::from(tag(input, row, meta)) << LEN_BITS;
                // SAFETY: the prefix sums give each (input, shard) its own
                // range of this shard's array, within its length.
                unsafe { outs[shard].0.add(at).write(Record { confirm: meta.c, len_tag, row: (base + row) as u32 }) };
            }
        });
        let mut rows: Vec<u32> = vec![0u32; total];
        let out = Out(rows.as_mut_ptr());
        let mut bases = [0u32; SHARDS + 1];
        for shard in 0..SHARDS {
            bases[shard + 1] = bases[shard] + sizes[shard] as u32;
        }
        let built: Vec<(HashTable<Name>, u32, S)> = records
            .par_iter()
            .enumerate()
            .map(|(shard, records)| {
                let out = out;
                let base = bases[shard];
                let mut state = init(shard);
                let mut table: HashTable<Name> = HashTable::with_capacity(records.len() * 5 / 8 + 16);
                let mut next = 0u32;
                let mut input = 0usize;
                for record in records {
                    let len = record.len_tag & LEN_MASK;
                    let (local, new) = match table.entry(
                        record.confirm,
                        |name| name.confirm == record.confirm && name.len == len,
                        |name| name.confirm,
                    ) {
                        Entry::Occupied(entry) => (entry.get().id - base, false),
                        Entry::Vacant(entry) => {
                            let id = next;
                            next += 1;
                            entry.insert(Name { confirm: record.confirm, len, id: base + id });
                            (id, true)
                        }
                    };
                    let row = record.row as usize;
                    // SAFETY: each row is routed to exactly one shard.
                    unsafe { out.0.add(row).write(base + local) };
                    // Records run in input order: advance to the row's input.
                    while starts_ref[input + 1] <= row {
                        input += 1;
                    }
                    visit(
                        &mut state,
                        &Row {
                            input,
                            row: row - starts_ref[input],
                            local,
                            new,
                            confirm: record.confirm,
                            len,
                            tag: (record.len_tag >> LEN_BITS) as u8,
                        },
                    );
                }
                (table, next, state)
            })
            .collect();
        let mut counts = [0u32; SHARDS];
        for (shard, (_, count, _)) in built.iter().enumerate() {
            counts[shard] = *count;
        }
        let (shards, states): (Vec<HashTable<Name>>, Vec<S>) =
            built.into_iter().map(|(table, _, state)| (table, state)).unzip();
        std::thread::spawn(move || drop(records));
        (Self { shards, bases, counts, starts, rows }, states)
    }

    /// The number of distinct names.
    pub fn len(&self) -> usize {
        self.counts.iter().map(|&count| count as usize).sum()
    }

    /// Exclusive bound of the ids: arrays indexed by id need this many.
    pub fn id_bound(&self) -> usize {
        self.bases[SHARDS] as usize
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The id of the name with this route hash, confirm hash and length.
    #[inline]
    pub fn find(&self, route: u64, confirm: u64, len: u32) -> Option<u32> {
        // Rows were named with lengths clipped the same way.
        let len = len.min(LEN_MASK);
        self.shards[shard_of(route)]
            .find(confirm, |name| name.confirm == confirm && name.len == len)
            .map(|name| name.id)
    }

    /// The id range shard `shard` owns (its names use a prefix of it).
    pub fn shard_ids(&self, shard: usize) -> std::ops::Range<u32> {
        self.bases[shard]..self.bases[shard + 1]
    }

    /// Input `input`'s row ids, parallel to the metadata it was built from.
    #[inline]
    pub fn rows(&self, input: usize) -> &[u32] {
        &self.rows[self.starts[input]..self.starts[input + 1]]
    }

    /// The global id of shard `shard`'s local id `local`.
    #[inline]
    pub fn id(&self, shard: usize, local: u32) -> u32 {
        self.bases[shard] + local
    }

    /// The shard a name id belongs to: ids are dense per shard.
    #[inline]
    pub fn shard_of_id(&self, id: u32) -> usize {
        self.bases.partition_point(|&base| base <= id) - 1
    }
}

#[cfg(test)]
mod tests;
