//! One numbering of a link's global names for archive selection and
//! resolution.
//!
//! Every input's global rows become occurrences sorted by resolution shard
//! (as resolution's phase 1 sorts a parsed file's), and each shard numbers
//! its names once, in input order. Each name gets a record of what one-pass
//! archive selection needs: its first archive definer and any others, its
//! earliest object and shared-library definitions, and whether an object
//! refers to it with hidden visibility or defines it as COMMON. Selection
//! then reads those records instead of hashing names into a map of its own.
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::{GsymMeta, NAME_SHARDS};
use bald_parallel_write::assume_init_prefix;
use bald_resolve_names::{Shard, ShardEntry};
use bald_resolve_occ::{FileOccurrences, Occ, OccName, RowKind};
use rayon::prelude::*;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// No input.
pub const NONE: u32 = u32::MAX;

/// Each resolution shard numbers its names in this many sub-buckets (by
/// the route hash's next bits), so the numbering runs as that many more
/// tasks; a name's number carries its sub-bucket in the top bits.
const SUBS: usize = 4;
const SUB_SHIFT: u32 = 30;
const BUCKETS: usize = NAME_SHARDS * SUBS;

const HIDDEN: u32 = 1 << 8;
const COMMON: u32 = 1 << 9;
const SHARD_MASK: u32 = 0xff;

/// What selection needs of one name.
pub struct Name {
    /// The first archive member defining it, by input position.
    pub first: u32,
    /// The earliest object definition (input position), or `NONE`.
    pub object: AtomicU32,
    /// The earliest shared-library definition (input position), or `NONE`.
    pub shared: AtomicU32,
    /// The bucket in the low byte, then `HIDDEN` and `COMMON`.
    flags: AtomicU32,
    /// Index of its definers in the shard's list when several archive
    /// members define it, else `NONE`.
    definers: u32,
}

impl Name {
    /// Whether an object refers to the name with hidden or protected
    /// visibility.
    #[inline]
    pub fn hidden(&self) -> bool {
        self.flags.load(Relaxed) & HIDDEN != 0
    }

    /// Whether an object defines the name as COMMON.
    #[inline]
    pub fn common(&self) -> bool {
        self.flags.load(Relaxed) & COMMON != 0
    }

    /// Whether an archive member defines the name.
    #[inline]
    pub fn archived(&self) -> bool {
        self.first != NONE
    }

    #[inline]
    fn bucket(&self) -> usize {
        (self.flags.load(Relaxed) & SHARD_MASK) as usize
    }
}

/// One bucket's names: the map from (confirm hash, length) to a name's
/// number, and the names' records by number.
pub struct ShardNames {
    map: Shard,
    pub names: Vec<Name>,
    definers: Vec<Vec<u32>>,
}

/// How an input's rows enter the numbering.
#[derive(Clone, Copy)]
pub enum Rows<'a> {
    /// Nothing: a shared library, or an input selection never reads.
    None,
    /// A lazy archive member's summary.
    Member(&'a [GsymMeta]),
    /// A parsed object's global rows.
    Object(&'a [GsymMeta]),
}

/// Every input's occurrences, numbered per shard.
pub struct LinkNames<'link> {
    /// Per input, its occurrences sorted by shard; each holds its name's
    /// number (`Occ::local`): its sub-bucket in the top bits, then its
    /// place in that bucket.
    pub per_file: Vec<FileOccurrences<'link>>,
    buckets: Vec<ShardNames>,
    /// Key ranges for resolution (`KeyTable::key_ranges`): range `t` is
    /// bucket `(t % NAME_SHARDS) * SUBS + t / NAME_SHARDS`, so it belongs to
    /// shard `t % NAME_SHARDS`.
    ranges: Vec<usize>,
    /// Each bucket's first index (its range's start).
    bases: Vec<usize>,
}

impl LinkNames<'_> {
    /// The record of the name with this route hash, confirm hash and length.
    #[inline]
    pub fn find(&self, hash: u64, confirm: u64, len: usize) -> Option<&Name> {
        let bucket = &self.buckets[bucket_of(hash)];
        let entry = bucket.map.find(confirm, |entry| entry.matches(confirm, len))?;
        Some(&bucket.names[(entry.global_index() & SUB_MASK) as usize])
    }

    /// The archive members defining `name` after its first, in input order.
    #[inline]
    pub fn definers(&self, name: &Name) -> &[u32] {
        if name.definers == NONE { &[] } else { &self.buckets[name.bucket()].definers[name.definers as usize] }
    }

    /// The record of input `file`'s occurrence `occ`, which lies in `shard`.
    #[inline]
    pub fn name_of(&self, shard: usize, occ: &Occ) -> &Name {
        let local = occ.local();
        &self.buckets[shard * SUBS + (local >> SUB_SHIFT) as usize].names[(local & SUB_MASK) as usize]
    }
}

const SUB_MASK: u32 = (1 << SUB_SHIFT) - 1;

/// A route hash's bucket: its shard's sub-buckets are consecutive.
#[inline]
fn bucket_of(hash: u64) -> usize {
    let shard = hash as usize & (NAME_SHARDS - 1);
    shard * SUBS + (hash as usize >> NAME_SHARDS.trailing_zeros()) % SUBS
}

/// Sort every input's rows into shard order and number each shard's names
/// in input order. `kind(input, row)` classifies the rows of inputs that
/// have them, once, while their metadata is read.
pub fn build<'link>(
    storage: &'link LinkStorage,
    inputs: &[Rows<'_>],
    kind: &(dyn Fn(usize, usize) -> RowKind + Sync),
) -> LinkNames<'link> {
    let empty: &'link [u32; NAME_SHARDS + 1] = storage.with_arena(|arena| {
        // SAFETY: metadata teardown drops owned containers without reading borrowed input.
        &*unsafe { arena.boxed_borrowed([0u32; NAME_SHARDS + 1]) }
    });
    let empty_starts: &'link [u32; BUCKETS + 1] = storage.with_arena(|arena| {
        // SAFETY: metadata teardown drops owned containers without reading borrowed input.
        &*unsafe { arena.boxed_borrowed([0u32; BUCKETS + 1]) }
    });
    let collect = |(input, rows): (usize, &Rows<'_>)| -> (FileOccurrences<'link>, &'link [u32; BUCKETS + 1]) {
        let metas = match *rows {
            Rows::None => return ((&[], empty), empty_starts),
            Rows::Member(metas) | Rows::Object(metas) => metas,
        };
        let mut counts = [0u32; BUCKETS];
        for m in metas {
            counts[bucket_of(m.h)] += 1;
        }
        let mut starts = [0u32; BUCKETS + 1];
        for bucket in 0..BUCKETS {
            starts[bucket + 1] = starts[bucket] + counts[bucket];
        }
        let offsets: [u32; NAME_SHARDS + 1] = std::array::from_fn(|shard| starts[shard * SUBS]);
        storage.with_arena(|arena| {
            let mut cursor = starts;
            let sorted = arena.slice_sparse_prefault::<Occ>(metas.len());
            for (row, m) in metas.iter().enumerate() {
                let bucket = bucket_of(m.h);
                let at = cursor[bucket] as usize;
                cursor[bucket] += 1;
                sorted[at].write(Occ::classified(row as u32, m.len, m.c, kind(input, row), true));
            }
            // SAFETY: the per-bucket counts partition the rows, and each row
            // advanced exactly one matching cursor.
            let sorted = unsafe { assume_init_prefix(sorted, sorted.len()) };
            // SAFETY: metadata teardown drops owned containers without reading borrowed input.
            let offsets = &*unsafe { arena.boxed_borrowed(offsets) };
            // SAFETY: as above.
            ((sorted, offsets), &*unsafe { arena.boxed_borrowed(starts) })
        })
    };
    let (per_file, buckets_of): (Vec<FileOccurrences<'link>>, Vec<&'link [u32; BUCKETS + 1]>) =
        inputs.par_iter().enumerate().map(collect).unzip();
    let number = |bucket: usize| -> ShardNames {
        let count: usize = buckets_of.iter().map(|starts| (starts[bucket + 1] - starts[bucket]) as usize).sum();
        let sub = ((bucket % SUBS) as u32) << SUB_SHIFT;
        let mut map: Shard = Shard::with_capacity_in(count / 2, ArenaAlloc::new(storage));
        let mut names: Vec<Name> = Vec::with_capacity(count / 2);
        let mut definers: Vec<Vec<u32>> = Vec::new();
        for (input, (((occs, _), starts), rows)) in per_file.iter().zip(&buckets_of).zip(inputs).enumerate() {
            let member = matches!(rows, Rows::Member(_));
            for occ in &occs[starts[bucket] as usize..starts[bucket + 1] as usize] {
                let OccName::Original { len, confirm } = occ.name() else { unreachable!("built unwrapped") };
                let local = map
                    .entry(confirm, |entry| entry.matches(confirm, len), ShardEntry::table_hash)
                    .or_insert_with(|| {
                        names.push(Name {
                            first: NONE,
                            object: AtomicU32::new(NONE),
                            shared: AtomicU32::new(NONE),
                            flags: AtomicU32::new(bucket as u32),
                            definers: NONE,
                        });
                        ShardEntry::new(confirm, len as u32, names.len() as u32 - 1)
                    })
                    .get()
                    .global_index();
                occ.set_local(sub | local);
                let name = &mut names[local as usize];
                let input = input as u32;
                match occ.kind() {
                    RowKind::Definition if member && len != 0 => {
                        if name.first == NONE {
                            name.first = input;
                        } else if name.first != input {
                            if name.definers == NONE {
                                name.definers = definers.len() as u32;
                                definers.push(vec![name.first]);
                            }
                            let list = &mut definers[name.definers as usize];
                            if list.last() != Some(&input) {
                                list.push(input);
                            }
                        }
                    }
                    RowKind::Definition if !member && *name.object.get_mut() == NONE => {
                        *name.object.get_mut() = input;
                    }
                    RowKind::Common if !member => *name.flags.get_mut() |= COMMON,
                    RowKind::HiddenReference | RowKind::HiddenWeakReference if !member => {
                        *name.flags.get_mut() |= HIDDEN;
                    }
                    _ => {}
                }
            }
        }
        ShardNames { map, names, definers }
    };
    let buckets: Vec<ShardNames> = (0..BUCKETS).into_par_iter().map(number).collect();
    let mut ranges = Vec::with_capacity(BUCKETS + 1);
    let mut bases = vec![0usize; BUCKETS];
    ranges.push(0usize);
    for range in 0..BUCKETS {
        let bucket = (range % NAME_SHARDS) * SUBS + range / NAME_SHARDS;
        bases[bucket] = ranges[range];
        ranges.push(ranges[range] + buckets[bucket].names.len().next_multiple_of(bald_resolve_names::KEY_WORD));
    }
    LinkNames { per_file, buckets, ranges, bases }
}

impl bald_resolve_names::KeyProbe for LinkNames<'_> {
    #[inline]
    fn key(&self, hash: u64, confirm: u64, len: usize) -> Option<usize> {
        let index = bucket_of(hash);
        let entry = self.buckets[index].map.find(confirm, |entry| entry.matches(confirm, len))?;
        Some(self.bases[index] + (entry.global_index() & SUB_MASK) as usize + 1)
    }
}

impl bald_resolve_names::KeyTable for LinkNames<'_> {
    fn name_key_bound(&self) -> usize {
        self.ranges.last().map_or(0, |end| end + 1)
    }
    fn key_ranges(&self) -> Option<&[usize]> {
        Some(&self.ranges)
    }
    fn filters_definitions(&self) -> bool {
        false
    }
    #[inline]
    fn adopted_key(&self, shard: usize, local: u32) -> Option<usize> {
        let bucket = shard * SUBS + (local >> SUB_SHIFT) as usize;
        Some(self.bases[bucket] + (local & SUB_MASK) as usize + 1)
    }
}
