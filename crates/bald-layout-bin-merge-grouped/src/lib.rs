//! Giant-link SHF_MERGE scan and dedup over groups of consecutive input
//! sections, the way Wild's string merger works: each group's fragments are
//! hashed once into per-shard runs, each shard walks the groups in input
//! order, and results land by fragment index, so each section's fragment
//! table is one sequential pass rather than a scatter.
//!
//! Output is that of the per-section route: the same hashes and shards, the
//! same first-occurrence order within (output name, shard), the same probe
//! table, alignment rule and per-section write coalescing.
use anyhow::Result;
use rayon::prelude::*;

use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_merge_core::long_table::Table as LongTable;
use bald_layout_bin_merge_core::{LARGE_MERGE_SHARDS, countable, shard_of};
use bald_layout_bin_merge_scan::emit_fragments;
use bald_layout_merge_types::{MergeFrag, MergeWrite};
use bald_parallel_write::SharedMut;

const SHARDS: usize = LARGE_MERGE_SHARDS;
/// Input bytes per scan group: enough to amortize a group's setup and the
/// shards' walk over the groups, few enough to spread across the pool.
const GROUP_BYTES: u64 = 256 << 10;
/// Input bytes scanned before they are deduplicated, by [`dedup_in_batches`].
const BATCH_BYTES: usize = 128 << 20;
/// A fragment's per-index word: its length above the shard's five bits.
const SHARD_BITS: u32 = SHARDS.trailing_zeros();
const _: () = core::assert!(1 << SHARD_BITS == SHARDS);
const MAX_LEN: u32 = u32::MAX >> SHARD_BITS;

#[derive(Clone, Copy, bytemuck::Zeroable)]
struct Rec {
    h: u64,
    h2: u64,
    len: u32,
    in_off: u32,
    input: u32,
    fragment: u32,
}

/// A group's records, shard by shard and in input order within each shard.
struct Group {
    records: Vec<Rec>,
    offsets: [u32; SHARDS + 1],
    counts: Vec<u32>,
}

/// Place `records` shard by shard, in order within each (a stable counting
/// sort). `placed` has as many. Returns where each shard starts, and the end.
fn place_records(records: &[Rec], placed: &mut [Rec]) -> [u32; SHARDS + 1] {
    let mut offsets = [0u32; SHARDS + 1];
    for record in records {
        offsets[shard_of::<SHARDS>(record.h) + 1] += 1;
    }
    for shard in 0..SHARDS {
        offsets[shard + 1] += offsets[shard];
    }
    let mut next = offsets;
    for record in records {
        let shard = shard_of::<SHARDS>(record.h);
        placed[next[shard] as usize] = *record;
        next[shard] += 1;
    }
    offsets
}

/// `placed` with `len` records of any contents.
#[inline(always)]
fn room(mut placed: Vec<Rec>, len: usize) -> Vec<Rec> {
    if placed.capacity() == 0 {
        return bytemuck::allocation::zeroed_vec::<Rec>(len);
    }
    placed.resize(len, bytemuck::Zeroable::zeroed());
    placed
}

impl Group {
    /// Sort `records`, in input order, into `placed`, an empty vector or an
    /// earlier group's.
    fn sorted(records: &[Rec], counts: Vec<u32>, placed: Vec<Rec>) -> Self {
        let mut placed = room(placed, records.len());
        let offsets = place_records(records, &mut placed);
        Self { records: placed, offsets, counts }
    }

    #[inline]
    fn shard(&self, shard: usize) -> &[Rec] {
        &self.records[self.offsets[shard] as usize..self.offsets[shard + 1] as usize]
    }
}

/// Every merge input's fragments, grouped and hashed.
pub struct Grouped {
    groups: Vec<Group>,
    /// Each merge input's first fragment index, plus the total.
    frag_start: Vec<usize>,
}

/// Where each input's fragments start among those of all, and their total.
fn frag_starts(groups: &[Group], inputs: usize) -> Vec<usize> {
    let mut starts = Vec::with_capacity(inputs + 1);
    let mut at = 0usize;
    for group in groups {
        for &count in &group.counts {
            starts.push(at);
            at += count as usize;
        }
    }
    starts.push(at);
    starts
}

impl Grouped {
    /// Number the fragments of `inputs` merge inputs, scanned as `groups`.
    fn new(groups: Vec<Group>, inputs: usize) -> Self {
        let frag_start = frag_starts(&groups, inputs);
        Grouped { groups, frag_start }
    }

    #[inline]
    pub fn fragments(&self, input: usize) -> usize {
        self.frag_start[input + 1] - self.frag_start[input]
    }
}

/// Scan `merge_inputs` in groups. `None` when a fragment is too long for the
/// per-fragment word, which the per-section route then handles.
pub fn scan(par: &bald_par::Par, files: &[FileRef<'_>], merge_inputs: &[InputSectionId]) -> Result<Option<Grouped>> {
    scan_reusing(par, files, merge_inputs, &mut Vec::new())
}

#[inline(always)]
fn section_size(files: &[FileRef<'_>], section: InputSectionId) -> u64 {
    files[section.file().index()].sections[section.section().index()].sh_size
}

/// Where the groups of `merge_inputs` start, and the end of the last one.
fn group_bounds(files: &[FileRef<'_>], merge_inputs: &[InputSectionId]) -> Vec<usize> {
    let mut bounds = Vec::with_capacity(8);
    bounds.push(0usize);
    let mut start = 0usize;
    let mut bytes = 0u64;
    for (index, &section) in merge_inputs.iter().enumerate() {
        bytes += section_size(files, section);
        if bytes >= GROUP_BYTES {
            start = index + 1;
            bounds.push(start);
            bytes = 0;
        }
    }
    if start != merge_inputs.len() {
        bounds.push(merge_inputs.len());
    }
    bounds
}

/// [`scan`] into the record vectors in `spare`, which it takes.
fn scan_reusing(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    merge_inputs: &[InputSectionId],
    spare: &mut Vec<Vec<Rec>>,
) -> Result<Option<Grouped>> {
    let bounds = group_bounds(files, merge_inputs);
    spare.resize_with(bounds.len() - 1, Vec::default);
    let groups: Vec<Option<Group>> = par
        .windows(&bounds, 2)
        .zip(std::mem::take(spare))
        .map(|(range, records)| scan_group(files, merge_inputs, range[0]..range[1], records))
        .collect::<Result<_>>()?;
    let Some(groups) = groups.into_iter().collect::<Option<Vec<Group>>>() else {
        return Ok(None);
    };
    Ok(Some(Grouped::new(groups, merge_inputs.len())))
}

/// The records of the sections scanned so far, in input order.
struct Recorder {
    records: Vec<Rec>,
    /// The section being scanned.
    input: u32,
    /// Its next fragment, and where that starts.
    fragment: u32,
    in_off: u32,
    too_long: bool,
}

impl Recorder {
    /// The next fragments are of section `input`.
    #[inline(always)]
    fn start(&mut self, input: u32) {
        self.input = input;
        self.fragment = 0;
        self.in_off = 0;
    }

    /// Record the next fragment of the section.
    #[inline(always)]
    fn note(&mut self, h: u64, h2: u64, len: u32) {
        self.too_long |= len > MAX_LEN;
        self.records.push(Rec { h, h2, len, in_off: self.in_off, input: self.input, fragment: self.fragment });
        self.fragment += 1;
        self.in_off = self.in_off.wrapping_add(len);
    }
}

/// Record the fragments of one section. Inlined into the workers' loop, the scan
/// ran out of registers and took 3 to 4% more instructions.
#[inline(never)]
fn record_section(files: &[FileRef<'_>], section: InputSectionId, group: &mut Recorder) -> Result<()> {
    emit_fragments(files[section.file().index()], section.section(), true, &mut |h, h2, len| group.note(h, h2, len))
}

std::thread_local! {
    static SCRATCH: std::cell::RefCell<Vec<Rec>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// This worker's scratch vector, with any contents. [`put_scratch`] gives it back.
#[inline(always)]
fn take_scratch() -> Vec<Rec> {
    SCRATCH.take()
}

#[inline(always)]
fn put_scratch(records: Vec<Rec>) {
    SCRATCH.set(records);
}

/// Scan `merge_inputs` in groups. `None` when a fragment is too long for the
/// per-fragment word, which the per-section route then handles.
///
/// A group's records are gathered in input order in this worker's scratch
/// (its capacity kept from group to group), then placed shard by shard in
/// one exactly sized vector: per-shard vectors doubling as they filled made
/// ~27 MB of copies and fresh pages on ruff.
fn scan_group(
    files: &[FileRef<'_>],
    merge_inputs: &[InputSectionId],
    inputs: std::ops::Range<usize>,
    records: Vec<Rec>,
) -> Result<Option<Group>> {
    let mut group = Recorder { records: take_scratch(), input: 0, fragment: 0, in_off: 0, too_long: false };
    group.records.clear();
    let mut counts = Vec::with_capacity(inputs.end - inputs.start);
    for input in inputs {
        let section = merge_inputs[input];
        group.start(input as u32);
        record_section(files, section, &mut group)?;
        counts.push(group.fragment);
    }
    let sorted = (!group.too_long).then(|| Group::sorted(&group.records, counts, records));
    put_scratch(group.records);
    Ok(sorted)
}

/// One shard's deduped bytes, alignment and unique writes per output name.
pub struct ShardOut<'link> {
    pub sizes: Vec<u64>,
    pub aligns: Vec<u64>,
    pub writes: Option<Vec<Vec<MergeWrite<'link>>>>,
}

/// Each merge input's output-name index, alignment and bytes.
#[derive(Clone, Copy)]
pub struct Inputs<'a, 'link> {
    pub name: &'a [u32],
    pub align: &'a [u64],
    pub data: &'a [&'link [u8]],
}

/// Takes the unique fragments of a shard, in output order. The loops below
/// give positions, so that Aeneas can translate them.
trait Sink {
    /// The next fragments are of this section, whose name is `name`.
    fn section(&mut self, input: u32, name: usize);
    fn push(&mut self, name: usize, start: u32, len: u32, out: u32);
}

/// The fragment tables of all sections, one after another.
trait Rows {
    /// # Safety
    ///
    /// `slot` must be in bounds, and no other thread may use it.
    unsafe fn put(&self, slot: usize, row: MergeFrag);
}

impl Rows for SharedMut<'_, MergeFrag> {
    #[inline(always)]
    unsafe fn put(&self, slot: usize, row: MergeFrag) {
        // SAFETY: the caller's contract.
        unsafe { self.write(slot, row) };
    }
}

/// The write records per output name, if they are kept.
struct WriteSink<'a, 'link> {
    data: &'a [&'link [u8]],
    writes: Option<Vec<Vec<MergeWrite<'link>>>>,
    /// The section's bytes, and the first write that its own may extend.
    current: &'link [u8],
    first: usize,
}

impl Sink for WriteSink<'_, '_> {
    #[inline(always)]
    fn section(&mut self, input: u32, name: usize) {
        self.current = self.data[input as usize];
        self.first = self.writes.as_ref().map_or(0, |writes| writes[name].len());
    }
    #[inline(always)]
    fn push(&mut self, name: usize, start: u32, len: u32, out: u32) {
        if let Some(writes) = self.writes.as_mut() {
            let write = MergeWrite::new(&self.current[start as usize..][..len as usize], out);
            write.push_coalesced(&mut writes[name], self.first, self.current);
        }
    }
}

/// One shard's distinct fragments so far, per output name.
struct Shard<'link> {
    tables: Vec<LongTable>,
    out: ShardOut<'link>,
}

/// The section of the last record that a shard placed.
#[derive(Clone, Copy)]
struct Current {
    input: u32,
    name: usize,
    align: u64,
}

impl<'link> Shard<'link> {
    fn new(capacity: &[usize], keep_writes: bool) -> Self {
        Self {
            tables: capacity.iter().map(|&n| LongTable::with_capacity(n)).collect(),
            out: ShardOut {
                sizes: vec![0u64; capacity.len()],
                aligns: vec![1u64; capacity.len()],
                writes: keep_writes.then(|| capacity.iter().map(|&n| Vec::with_capacity(n)).collect::<Vec<_>>()),
            },
        }
    }

    /// Place the fragments of shard `sh`, first occurrence first, and write
    /// their entries in `frags`, `grouped`'s fragments in order.
    fn place(&mut self, sh: usize, grouped: &Grouped, inputs: Inputs<'_, 'link>, frags: &SharedMut<'_, MergeFrag>) {
        let Self { tables, out: ShardOut { sizes, aligns, writes } } = self;
        let mut sink = WriteSink { data: inputs.data, writes: writes.take(), current: &[], first: 0 };
        place_groups(&grouped.groups, sh, &grouped.frag_start, inputs, tables, sizes, aligns, frags, &mut sink);
        *writes = sink.writes;
    }
}

/// Place the runs of shard `sh`, group by group.
#[expect(clippy::too_many_arguments, reason = "the state of a shard, whose borrows Aeneas needs apart")]
#[inline(always)]
fn place_groups<R: Rows, S: Sink>(
    groups: &[Group],
    sh: usize,
    frag_start: &[usize],
    inputs: Inputs<'_, '_>,
    tables: &mut [LongTable],
    sizes: &mut [u64],
    aligns: &mut [u64],
    frags: &R,
    sink: &mut S,
) {
    let mut current = Current { input: u32::MAX, name: 0, align: 1 };
    for group in groups {
        current = place_run(group.shard(sh), sh, frag_start, inputs, tables, sizes, aligns, current, frags, sink);
    }
}

#[inline(always)]
fn prefetch_record(tables: &[LongTable], inputs: Inputs<'_, '_>, next: &Rec) {
    tables[inputs.name[next.input as usize] as usize].prefetch(next.h);
}

/// The output offset of a record's fragment, and whether it is new.
#[inline(always)]
fn place_record<S: Sink>(
    record: &Rec,
    inputs: Inputs<'_, '_>,
    name: usize,
    align: u64,
    table: &mut LongTable,
    local: &mut u64,
    sink: &mut S,
) -> (u32, bool) {
    let fragment = &inputs.data[record.input as usize][record.in_off as usize..][..record.len as usize];
    // Alignment one is so common that it has its own copy of the probe.
    let (out, owned) = if align == 1 {
        table.get_or_insert::<false>((record.h, record.h2), fragment, 1, local)
    } else {
        table.get_or_insert::<true>((record.h, record.h2), fragment, align, local)
    };
    if owned {
        sink.push(name, record.in_off, record.len, out as u32);
    }
    (out as u32, owned)
}

/// Place one group's run of a shard, after `current`'s section.
#[expect(clippy::too_many_arguments, reason = "the state of a shard, whose borrows Aeneas needs apart")]
#[inline(always)]
fn place_run<R: Rows, S: Sink>(
    run: &[Rec],
    sh: usize,
    frag_start: &[usize],
    inputs: Inputs<'_, '_>,
    tables: &mut [LongTable],
    sizes: &mut [u64],
    aligns: &mut [u64],
    mut current: Current,
    frags: &R,
    sink: &mut S,
) -> Current {
    for (index, record) in run.iter().enumerate() {
        if let Some(next) = run.get(index + 8) {
            prefetch_record(tables, inputs, next);
        }
        if record.input != current.input {
            // A section's run: its name, alignment and the write
            // records it may coalesce, as one per-section call.
            let name = inputs.name[record.input as usize] as usize;
            let align = inputs.align[record.input as usize];
            aligns[name] = aligns[name].max(align);
            sink.section(record.input, name);
            current = Current { input: record.input, name, align };
        }
        let Current { name, align, .. } = current;
        let (out, owned) = place_record(record, inputs, name, align, &mut tables[name], &mut sizes[name], sink);
        let slot = frag_start[record.input as usize] + record.fragment as usize;
        let entry = MergeFrag { in_off: record.in_off, out_off: out, len: record.len, owned, shard: sh as u8 };
        // SAFETY: each fragment is in exactly one shard's run, so
        // this shard is its slot's only writer.
        unsafe { frags.put(slot, entry) };
    }
    current
}

/// Cut the table of all fragments into one for each input, and add them to
/// `tables`.
fn cut_tables<'link>(
    frags: &'link mut [MergeFrag],
    starts: &[usize],
    mut tables: Vec<&'link mut [MergeFrag]>,
) -> Vec<&'link mut [MergeFrag]> {
    let mut rest = frags;
    for input in 0..starts.len() - 1 {
        let (table, tail) = std::mem::take(&mut rest).split_at_mut(starts[input + 1] - starts[input]);
        rest = tail;
        tables.push(table);
    }
    tables
}

/// Place the fragments of every shard. Each shard writes the entries of its
/// own ones in `frags`.
fn place_shards<'link>(
    par: &bald_par::Par,
    shards: &mut [Shard<'link>],
    grouped: &Grouped,
    inputs: Inputs<'_, 'link>,
    frags: &mut [MergeFrag],
) {
    let writer = SharedMut::new(frags);
    par.iter_mut(shards).enumerate().with_max_len(1).for_each(|(sh, shard)| shard.place(sh, grouped, inputs, &writer));
}

/// Place every fragment of `grouped` and add each input's fragment table to
/// `tables`.
fn place_all<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    shards: &mut [Shard<'link>],
    grouped: &Grouped,
    inputs: Inputs<'_, 'link>,
    tables: Vec<&'link mut [MergeFrag]>,
) -> Vec<&'link mut [MergeFrag]> {
    let total = *grouped.frag_start.last().expect("fragment starts end with the total");
    let frags = storage.with_arena(|arena| arena.slice_parallel_prefault::<MergeFrag>(par, total));
    place_shards(par, shards, grouped, inputs, frags);
    cut_tables(frags, &grouped.frag_start, tables)
}

/// Each merge input's fragments, and each shard's distinct ones.
type Deduplicated<'link> = (Vec<&'link mut [MergeFrag]>, Vec<ShardOut<'link>>);

/// Deduplicate every fragment, first occurrence first within each (output
/// name, shard), and return each merge input's fragment table in input
/// order, with shard-local output offsets (binning's finish adds the shard
/// bases), beside each shard's totals. The shards write the tables' entries
/// as they place fragments: a later pass over per-fragment result words
/// took ruff's link 0.9 ms after the dedup.
pub fn dedup<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    grouped: &Grouped,
    inputs: Inputs<'_, 'link>,
    capacity: &[usize],
    keep_writes: bool,
) -> Deduplicated<'link> {
    let mut shards: Vec<_> = par.into_iter(0..SHARDS).map(|_| Shard::new(capacity, keep_writes)).collect();
    let tables = Vec::with_capacity(grouped.frag_start.len() - 1);
    let tables = place_all(par, storage, &mut shards, grouped, inputs, tables);
    (tables, shards.into_iter().map(|shard| shard.out).collect())
}

/// The end of the batch that starts at `start`.
#[expect(clippy::needless_range_loop, reason = "Aeneas translates ranges")]
fn batch_end(data: &[&[u8]], start: usize) -> usize {
    let mut bytes = 0usize;
    for index in start..data.len() {
        bytes += data[index].len();
        if bytes >= BATCH_BYTES {
            return index + 1;
        }
    }
    data.len()
}

/// [`scan_reusing`] and [`place_all`] of one batch after the other. Aeneas
/// translates the loop as a function of its own.
fn place_batches<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    inputs: Inputs<'_, 'link>,
    shards: &mut [Shard<'link>],
) -> Result<Option<Vec<&'link mut [MergeFrag]>>> {
    let mut tables = Vec::with_capacity(merge_inputs.len());
    let mut spare = Vec::new();
    let mut start = 0;
    while start < merge_inputs.len() {
        let batch = start..batch_end(inputs.data, start);
        start = batch.end;
        let Some(grouped) = scan_reusing(par, files, &merge_inputs[batch.clone()], &mut spare)? else {
            return Ok(None);
        };
        let inputs = Inputs {
            name: &inputs.name[batch.clone()],
            align: &inputs.align[batch.clone()],
            data: &inputs.data[batch],
        };
        tables = place_all(par, storage, shards, &grouped, inputs, tables);
        spare = grouped.groups.into_iter().map(|group| group.records).collect();
    }
    Ok(Some(tables))
}

/// [`scan`] and [`dedup`] of any number of inputs, `BATCH_BYTES` at a time.
/// A record takes 32 bytes. Scanned at once, debug Clang's 108 million
/// strings wrote 3.5 GB of fresh pages; here each batch reuses the vectors
/// of the one before. `None` as for [`scan`].
pub fn dedup_in_batches<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    inputs: Inputs<'_, 'link>,
    capacity: &[usize],
    keep_writes: bool,
) -> Result<Option<Deduplicated<'link>>> {
    // Each fragment has a byte.
    let bytes: usize = inputs.data.iter().map(|data| data.len()).sum();
    if !countable(bytes, bytes as u64, inputs.align.iter().copied().max().unwrap_or(1)) {
        anyhow::bail!("the merged sections are too large for their alignment");
    }
    let mut shards: Vec<_> = par.into_iter(0..SHARDS).map(|_| Shard::new(capacity, keep_writes)).collect();
    let Some(tables) = place_batches(par, storage, files, merge_inputs, inputs, &mut shards)? else {
        return Ok(None);
    };
    Ok(Some((tables, shards.into_iter().map(|shard| shard.out).collect())))
}

#[cfg(test)]
mod tests;
