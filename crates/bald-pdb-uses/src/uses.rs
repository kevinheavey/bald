//! Use counts an incremental PDB's re-placing state keeps: per TPI record,
//! how many entries of the modules' type maps name it, and per file-scope
//! S_UDT/S_CONSTANT global record, how many entries of the modules'
//! global-reference lists name it. A re-placing patch moves the edited
//! modules' uses from their old graphs and lists to their new ones, and
//! what no module uses any more is retired.
//!
//! Each table is a file: a header naming the PDB GUID it holds for, an
//! array that only grows at its end (a patch appends records, never moves
//! one), a checksum of each block of the array, and one of the header and
//! those. A patch reads the arrays where they lie, checks the blocks whose
//! counts it moves, keeps what it changes beside them, and writes back the
//! header, those entries, what it appended and the checksums: its work
//! follows the edited modules, not the tables.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Index, Map, Space};
use bald_input_cache_check::blob_check;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

const MAGIC: &[u8; 8] = b"BUSEREFS";
/// The globals table's magic when every name in the PDB's globals and
/// publics hashes is ASCII: each bucket is then in one total order, which a
/// patch merges new names into instead of sorting the bucket again.
const ASCII_MAGIC: &[u8; 8] = b"BUSEREFA";
const HEADER: usize = 32;
/// A count this large stays: it is never decremented, nor retired.
const SATURATED: u16 = u16::MAX;
/// The bytes of a table's array that one checksum covers.
const BLOCK: usize = 4096;
/// Changed entries this close together are written as one run.
const GAP: usize = 64;

/// A table file's changes: writes at offsets, and its new length.
pub type FileWrites = (Vec<(u64, Vec<u8>)>, u64);

/// Each TPI record's count of type-map entries naming it, over `maps`.
pub fn count_types(par: &bald_par::Par, maps: &[Map], len: usize) -> Vec<u16> {
    let counts: Vec<AtomicU32> = par.into_iter(0..len).map(|_| AtomicU32::new(0)).collect();
    // Modules naming one compiler PDB share its map, and those using one
    // precompiled header the start of its map, of up to millions of entries:
    // count each once, for all the modules that have it.
    let mut shared: FxHashMap<(*const Index, usize), (&[Index], u32)> = FxHashMap::default();
    for list in maps.iter().flat_map(|map| [&map.records.own()[..], map.records.prefix()]) {
        if !list.is_empty() {
            let entry = shared.entry((list.as_ptr(), list.len())).or_insert((list, 0));
            entry.1 = entry.1.saturating_add(1);
        }
    }
    let distinct: Vec<(&[Index], u32)> = shared.into_values().collect();
    par.iter(&distinct).for_each(|&(list, modules)| {
        let modules = modules.min(u32::from(SATURATED));
        for index in list {
            if index.space == Space::Type
                && index.value != u32::MAX
                && let Some(count) = counts.get((index.value - FIRST) as usize)
                // A saturated count, as a type every module uses soon is,
                // is only read: no thread contends for it any more.
                && count.load(Relaxed) < u32::from(SATURATED)
            {
                count.fetch_add(modules, Relaxed);
            }
        }
    });
    par.into_iter(counts).map(|count| count.into_inner().min(u32::from(SATURATED)) as u16).collect()
}

fn header(magic: &[u8; 8], guid: &[u8; 16], len: usize) -> Vec<u8> {
    table::<0>(magic, guid, len)
}

/// A table's header, with room for its `len` entries of `N` bytes and their
/// checksums.
fn table<const N: usize>(magic: &[u8; 8], guid: &[u8; 16], len: usize) -> Vec<u8> {
    let capacity = (len.checked_mul(N))
        .and_then(|bytes| bytes.checked_add(HEADER + (bytes.div_ceil(BLOCK) + 1) * 4))
        .expect("PDB use table exceeds address space");
    let mut out = Vec::with_capacity(capacity);
    out.extend_from_slice(magic);
    out.extend_from_slice(guid);
    out.extend_from_slice(&(len as u64).to_le_bytes());
    out
}

/// End a table with the checksum of each block of its array.
fn seal(par: &bald_par::Par, table: &mut Vec<u8>) {
    let array = &table[HEADER..];
    let checks: Vec<u32> = if array.len() < 1 << 20 {
        array.chunks(BLOCK).map(blob_check).collect()
    } else {
        par.chunks(array, BLOCK).with_min_len(32).map(blob_check).collect()
    };
    let end = trailer(&table[..HEADER], &checks);
    table.extend_from_slice(&end);
}

/// The blocks' checksums, and one of the table's `header` and them.
fn trailer(header: &[u8], checks: &[u32]) -> Vec<u8> {
    let mut all = Vec::with_capacity(HEADER + checks.len() * 4 + 4);
    all.extend_from_slice(header);
    all.extend(checks.iter().flat_map(|check| check.to_le_bytes()));
    let check = blob_check(&all);
    all.extend_from_slice(&check.to_le_bytes());
    all.drain(..HEADER);
    all
}

/// The full link's table files: `types` from `count_types`, and the
/// modules' global-reference lists; `names_ascii` if every name in the
/// globals and publics hashes is ASCII.
pub fn encode(
    par: &bald_par::Par,
    guid: [u8; 16],
    types: &[u16],
    references: &[Vec<u32>],
    names_ascii: bool,
) -> [Vec<u8>; 2] {
    encode_tables(par, guid, types, references, names_ascii).into_wire()
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UseTables<T>([T; 2]);
impl<T> UseTables<T> {
    pub fn from_wire(rows: [T; 2]) -> Self {
        Self(rows)
    }
    pub fn as_wire(&self) -> &[T; 2] {
        &self.0
    }
    pub fn into_wire(self) -> [T; 2] {
        self.0
    }
    pub fn types(&self) -> &T {
        &self.0[0]
    }
    pub fn globals(&self) -> &T {
        &self.0[1]
    }
}
pub fn encode_tables(
    par: &bald_par::Par,
    guid: [u8; 16],
    types: &[u16],
    references: &[Vec<u32>],
    names_ascii: bool,
) -> UseTables<Vec<u8>> {
    let mut offsets: Vec<u32> = references.iter().flatten().copied().collect();
    // Debug links reference millions of globals.
    par.sort_unstable(&mut offsets);
    // Count distinct offsets for an exact allocation, even when many modules
    // share globals. Serialize runs without a second table of counted pairs.
    let globals = if offsets.first() == offsets.last() {
        // Sorted endpoints prove a single run; do not rescan shared globals.
        usize::from(!offsets.is_empty())
    } else {
        1 + offsets.windows(2).filter(|pair| pair[0] != pair[1]).count()
    };
    let mut global_file = table::<8>(globals_magic(names_ascii), &guid, globals);
    let mut append = |run: &[u32]| {
        // The fold preserves the original checked-overflow behavior in debug.
        let count = run.iter().fold(0u32, |count, _| count + 1);
        let record = u64::from(run[0]) | (u64::from(count) << 32);
        global_file.extend_from_slice(&record.to_le_bytes());
    };
    if globals == 1 {
        append(&offsets);
    } else {
        for run in offsets.chunk_by(|a, b| a == b) {
            append(run);
        }
    }
    // Release reference scratch before allocating the unrelated type file.
    drop(offsets);
    seal(par, &mut global_file);
    let mut type_file = table::<2>(MAGIC, &guid, types.len());
    type_file.extend(types.iter().flat_map(|count| count.to_le_bytes()));
    seal(par, &mut type_file);
    UseTables([type_file, global_file])
}

fn globals_magic(names_ascii: bool) -> &'static [u8; 8] {
    if names_ascii { ASCII_MAGIC } else { MAGIC }
}

/// A table's entries as read, and the checksums of their blocks.
struct Entries<'a, const N: usize> {
    entries: &'a [[u8; N]],
    checks: Vec<u32>,
    /// The blocks found to match their checksums.
    sound: Vec<bool>,
}

impl<'a, const N: usize> Entries<'a, N> {
    const PER_BLOCK: usize = BLOCK / N;

    /// `bytes`' table, if it holds one for the PDB whose GUID is `guid`.
    fn decode(bytes: &'a [u8], guid: &[u8]) -> Option<Self> {
        let len = usize::try_from(Le::read::<u64>(bytes, 24)?).ok()?;
        if (bytes.get(..8)? != MAGIC && bytes[..8] != *ASCII_MAGIC) || bytes[8..24] != *guid {
            return None;
        }
        let (entries, end) = bytes.get(HEADER..)?.split_at_checked(len.checked_mul(N)?)?;
        let (checks, rest) = end.as_chunks::<4>();
        let checks: Vec<u32> = checks.split_last()?.1.iter().map(|check| u32::from_le_bytes(*check)).collect();
        if !rest.is_empty()
            || checks.len() != entries.len().div_ceil(BLOCK)
            || trailer(&bytes[..HEADER], &checks) != *end
        {
            return None;
        }
        Some(Self { entries: entries.as_chunks().0, sound: vec![false; checks.len()], checks })
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    /// Fail unless the block of entry `i` is as it was written. The checksum
    /// of a block that changes is only ever made of one checked here.
    #[inline]
    fn check(&mut self, i: usize) -> Result<()> {
        let block = i / Self::PER_BLOCK;
        if self.sound.get(block) == Some(&false) {
            let start = block * Self::PER_BLOCK;
            let entries = &self.entries[start..self.len().min(start + Self::PER_BLOCK)];
            ensure!(blob_check(entries.as_flattened()) == self.checks[block], "a use-count table is damaged");
            self.sound[block] = true;
        }
        Ok(())
    }

    /// Fail unless what a table that grows appends to is as it was written.
    fn check_end(&mut self) -> Result<()> {
        self.check(self.len().saturating_sub(1))
    }
}

/// The counts as a patch sees them: the tables as read, and its changes.
pub struct Uses<'a> {
    guid: [u8; 16],
    types: Entries<'a, 2>,
    /// Changed type counts below the table's end, and those past it.
    changed_types: FxHashMap<usize, u16>,
    new_types: Vec<u16>,
    /// Global record offsets and counts, by offset.
    globals: Entries<'a, 8>,
    changed_globals: FxHashMap<usize, u32>,
    new_globals: Vec<(u32, u32)>,
    /// Whether every name in the globals and publics hashes is ASCII.
    names_ascii: bool,
}

impl<'a> Uses<'a> {
    /// The counts in the table files `types` and `globals`, if they are
    /// for the PDB whose GUID is `guid`.
    pub fn decode(types: &'a [u8], globals: &'a [u8], guid: &[u8]) -> Option<Self> {
        Some(Self {
            guid: guid.try_into().ok()?,
            types: Entries::decode(types, guid)?,
            changed_types: FxHashMap::default(),
            new_types: Vec::new(),
            globals: Entries::decode(globals, guid)?,
            changed_globals: FxHashMap::default(),
            new_globals: Vec::new(),
            names_ascii: globals.get(..8) == Some(&ASCII_MAGIC[..]),
        })
    }

    /// Whether every name in the PDB's globals and publics hashes is ASCII,
    /// as far as the tables know.
    pub fn names_ascii(&self) -> bool {
        self.names_ascii
    }

    /// Record whether every name in the hashes is ASCII after the patch.
    pub fn set_names_ascii(&mut self, names_ascii: bool) {
        self.names_ascii = names_ascii;
    }

    fn type_len(&self) -> usize {
        self.types.len() + self.new_types.len()
    }

    pub fn type_count(&self, index: u32) -> u16 {
        let i = (index - FIRST) as usize;
        match self.changed_types.get(&i) {
            Some(&count) => count,
            None if i < self.types.len() => u16::from_le_bytes(self.types.entries[i]),
            None => self.new_types.get(i - self.types.len()).copied().unwrap_or(0),
        }
    }

    fn set_type(&mut self, i: usize, count: u16) {
        if i < self.types.len() {
            self.changed_types.insert(i, count);
        } else {
            self.new_types[i - self.types.len()] = count;
        }
    }

    /// Move a module's type uses from its `old` map to its `new` one in a
    /// stream of `len` TPI records; returns the indices no map names any
    /// more.
    pub fn move_types(&mut self, old: &Map, new: &Map, len: usize) -> Result<FxHashSet<u32>> {
        ensure!(len >= self.type_len(), "the TPI stream shrank");
        if len > self.type_len() {
            self.types.check_end()?;
        }
        self.new_types.resize(len - self.types.len(), 0);
        fn slots(map: &Map) -> impl Iterator<Item = u32> + '_ {
            (map.records.iter())
                .filter(|index| index.space == Space::Type && index.value != u32::MAX)
                .map(|index| index.value)
        }
        // Old slots are revisited after additions to determine retirement. Keep
        // that compact list, but consume new slots directly without a copy.
        let old: Vec<_> = slots(old).collect();
        let end = FIRST as usize + len;
        for &index in &old {
            ensure!((index as usize) < end, "a type use is out of range");
            self.types.check((index - FIRST) as usize)?;
            let count = self.type_count(index);
            if count != SATURATED {
                let count = count.checked_sub(1).context("a type use count underflows")?;
                self.set_type((index - FIRST) as usize, count);
            }
        }
        for index in slots(new) {
            ensure!((index as usize) < end, "a type use is out of range");
            self.types.check((index - FIRST) as usize)?;
            let count = self.type_count(index).saturating_add(1);
            self.set_type((index - FIRST) as usize, count);
        }
        Ok(old.into_iter().filter(|&index| self.type_count(index) == 0).collect())
    }

    fn global(&self, at: usize) -> (u32, u32) {
        match self.globals.entries.get(at) {
            Some(entry) => {
                let offset = Le::get_at::<u32>(entry, 0);
                let count = u32::from_le_bytes(entry[4..].try_into().unwrap());
                let count = self.changed_globals.get(&at).copied().unwrap_or(count);
                (offset, count)
            }
            None => self.new_globals[at - self.globals.len()],
        }
    }

    fn find_global(&self, offset: u32) -> Option<usize> {
        let read = self.globals.entries.binary_search_by_key(&offset, |e| Le::get_at::<u32>(e, 0));
        read.ok().or_else(|| {
            let at = (self.new_globals.binary_search_by_key(&offset, |g| g.0)).ok()?;
            Some(self.globals.len() + at)
        })
    }

    fn set_global(&mut self, at: usize, count: u32) {
        if at < self.globals.len() {
            self.changed_globals.insert(at, count);
        } else {
            self.new_globals[at - self.globals.len()].1 = count;
        }
    }

    /// Move a module's global-record uses from its `old` reference list to
    /// its `new` one; returns the record offsets no list names any more.
    pub fn move_globals(&mut self, old: &[u32], new: &[u32]) -> Result<Vec<u32>> {
        for &offset in old {
            let at = (self.find_global(offset)).context("a global use is not counted")?;
            self.globals.check(at)?;
            let count = self.global(at).1.checked_sub(1);
            self.set_global(at, count.context("a global use count underflows")?);
        }
        for &offset in new {
            if let Some(at) = self.find_global(offset) {
                self.globals.check(at)?;
                self.set_global(at, self.global(at).1 + 1);
                continue;
            }
            // A record the patch appended follows every counted one.
            self.globals.check_end()?;
            let last = self.globals.len() + self.new_globals.len();
            ensure!(last == 0 || self.global(last - 1).0 < offset, "a new global precedes counted ones");
            self.new_globals.push((offset, 1));
        }
        let mut gone: Vec<u32> = (old.iter().copied())
            .filter(|&offset| self.find_global(offset).is_some_and(|at| self.global(at).1 == 0))
            .collect();
        gone.sort_unstable();
        gone.dedup();
        Ok(gone)
    }

    /// What to write to the table files for the counts as they are now, for
    /// the PDB whose GUID is now `guid`: the headers, runs of the entries
    /// changed below the tables' ends, and the entries past them.
    pub fn writes(&mut self, guid: [u8; 16]) -> [FileWrites; 2] {
        self.table_writes(guid).into_wire()
    }
    pub fn table_writes(&mut self, guid: [u8; 16]) -> UseTables<FileWrites> {
        self.guid = guid;
        let types = runs(
            (MAGIC, &self.guid),
            &self.types,
            self.type_len(),
            self.changed_types.keys().copied().collect(),
            |i| self.type_count(FIRST + i as u32).to_le_bytes(),
        );
        let globals = runs(
            (globals_magic(self.names_ascii), &self.guid),
            &self.globals,
            self.globals.len() + self.new_globals.len(),
            self.changed_globals.keys().copied().collect(),
            |at| {
                let (offset, count) = self.global(at);
                (u64::from(offset) | (u64::from(count) << 32)).to_le_bytes()
            },
        );
        UseTables([types, globals])
    }
}

/// One table file's writes: the header for `len` entries of `N` bytes,
/// the `changed` entries of `old` in runs, those past its end, and the
/// checksums.
fn runs<const N: usize>(
    (magic, guid): (&[u8; 8], &[u8; 16]),
    old: &Entries<'_, N>,
    len: usize,
    mut changed: Vec<usize>,
    entry: impl Fn(usize) -> [u8; N],
) -> FileWrites {
    let (read, per_block) = (old.len(), Entries::<N>::PER_BLOCK);
    let header = header(magic, guid, len);
    let mut checks = old.checks.clone();
    changed.sort_unstable();
    let mut block = Vec::with_capacity(BLOCK);
    for run in changed.chunk_by(|a, b| a / per_block == b / per_block) {
        let at = run[0] / per_block;
        let start = at * per_block;
        block.clear();
        block.extend_from_slice(old.entries[start..read.min(start + per_block)].as_flattened());
        for &i in run {
            block[(i - start) * N..][..N].copy_from_slice(&entry(i));
        }
        checks[at] = blob_check(&block);
    }
    if read < len {
        checks.truncate(read / per_block);
        for start in (checks.len() * per_block..len).step_by(per_block) {
            block.clear();
            block.extend((start..len.min(start + per_block)).flat_map(&entry));
            checks.push(blob_check(&block));
        }
    }
    let end = trailer(&header, &checks);
    let mut writes = vec![(0, header)];
    let mut at = 0;
    while at < changed.len() {
        let start = changed[at];
        let mut end = start + 1;
        while at + 1 < changed.len() && changed[at + 1] < end + GAP {
            at += 1;
            end = changed[at] + 1;
        }
        at += 1;
        let bytes: Vec<u8> = (start..end).flat_map(&entry).collect();
        writes.push(((HEADER + start * N) as u64, bytes));
    }
    let mut tail: Vec<u8> = (read..len).flat_map(&entry).collect();
    tail.extend_from_slice(&end);
    writes.push(((HEADER + read * N) as u64, tail));
    (writes, (HEADER + len * N + end.len()) as u64)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_codeview_types::Index;

    fn map(values: &[u32]) -> Map {
        Map::embedded(values.iter().map(|&value| Index { space: Space::Type, value }).collect())
    }

    /// A table file with `writes` applied, as a patch commits them.
    fn apply(mut file: Vec<u8>, (writes, len): &FileWrites) -> Vec<u8> {
        file.resize(*len as usize, 0);
        for (at, bytes) in writes {
            file[*at as usize..*at as usize + bytes.len()].copy_from_slice(bytes);
        }
        file
    }

    #[test]
    fn moving_mixed_slots_preserves_duplicates_and_saturation() {
        let old = Map::embedded(vec![
            Index { space: Space::Type, value: FIRST },
            Index { space: Space::Type, value: FIRST },
            Index { space: Space::Type, value: FIRST + 1 },
            Index { space: Space::Id, value: 0 },
            Index { space: Space::Type, value: u32::MAX },
        ]);
        let new = Map::embedded(vec![
            Index { space: Space::Id, value: u32::MAX },
            Index { space: Space::Type, value: FIRST },
            Index { space: Space::Type, value: FIRST + 2 },
            Index { space: Space::Type, value: FIRST + 2 },
        ]);
        let [types, globals] = bald_test_support_par::par(|par| encode(par, [7; 16], &[2, u16::MAX], &[], false));
        let mut uses = Uses::decode(&types, &globals, &[7; 16]).unwrap();
        assert!(uses.move_types(&old, &new, 3).unwrap().is_empty());
        assert_eq!((0..3).map(|i| uses.type_count(FIRST + i)).collect::<Vec<_>>(), [1, u16::MAX, 2]);
        assert_eq!(uses.move_types(&new, &Map::default(), 3).unwrap(), FxHashSet::from_iter([FIRST, FIRST + 2]));
        assert_eq!(uses.type_count(FIRST + 1), u16::MAX);
        assert!(uses.move_types(&Map::default(), &map(&[FIRST + 3]), 3).is_err());
    }

    #[test]
    fn the_globals_table_keeps_whether_every_name_is_ascii() {
        for names_ascii in [true, false] {
            let [types, globals] =
                bald_test_support_par::par(|par| encode(par, [7; 16], &[1], &[vec![8]], names_ascii));
            let mut uses = Uses::decode(&types, &globals, &[7; 16]).unwrap();
            assert_eq!(uses.names_ascii(), names_ascii);
            // A patch that adds a name that is not ASCII says so.
            uses.set_names_ascii(false);
            let [(type_writes, _), (global_writes, _)] = uses.writes([9; 16]);
            assert_eq!(&type_writes[0].1[..8], MAGIC);
            assert_eq!(&global_writes[0].1[..8], MAGIC);
        }
        let [types, globals] = bald_test_support_par::par(|par| encode(par, [7; 16], &[1], &[vec![8]], true));
        let mut uses = Uses::decode(&types, &globals, &[7; 16]).unwrap();
        let [_, (global_writes, _)] = uses.writes([9; 16]);
        assert_eq!(&global_writes[0].1[..8], ASCII_MAGIC);
    }

    /// Whichever byte is damaged, a patch either fails or does what it
    /// does of the whole tables, and never writes a damaged block a checksum.
    #[test]
    fn a_damaged_count_is_never_moved() {
        let count = 5000;
        let counts: Vec<u16> = (0..count).map(|i| i % 7 + 1).collect();
        let references: Vec<Vec<u32>> = vec![(0..u32::from(count)).map(|i| i * 8).collect(); 3];
        let tables = bald_test_support_par::par(|par| encode(par, [7; 16], &counts, &references, true));
        let last = FIRST + u32::from(count) - 1;
        let (old, new) = (map(&[FIRST + 1, FIRST + 2100]), map(&[FIRST + 2100, last]));
        let patch = |tables: &[Vec<u8>; 2], len: usize| {
            let mut uses = Uses::decode(&tables[0], &tables[1], &[7; 16])?;
            let gone = uses.move_types(&old, &new, len).ok()?;
            let dead = uses.move_globals(&[8, 16_000], &[16_000, 24, u32::from(count) * 8]).ok()?;
            Some((gone, dead, uses.writes([9; 16])))
        };
        for len in [usize::from(count), usize::from(count) + 3000] {
            let (gone, dead, writes) = patch(&tables, len).unwrap();
            let after: Vec<_> = tables.iter().zip(&writes).map(|(file, w)| apply(file.clone(), w)).collect();
            let mut uses = Uses::decode(&after[0], &after[1], &[9; 16]).unwrap();
            for i in 0..uses.types.len() {
                uses.types.check(i).unwrap();
            }
            for i in 0..uses.globals.len() {
                uses.globals.check(i).unwrap();
            }
            for table in 0..2 {
                for at in (0..tables[table].len())
                    .step_by(61)
                    .chain(0..40)
                    .chain(tables[table].len() - 40..tables[table].len())
                {
                    let mut damaged = tables.clone();
                    damaged[table][at] ^= 2;
                    let Some((g, d, w)) = patch(&damaged, len) else { continue };
                    assert_eq!((&g, &d), (&gone, &dead), "table {table} byte {at}");
                    let file = apply(damaged[table].clone(), &w[table]);
                    let other = after[1 - table].clone();
                    let files = if table == 0 { [file, other] } else { [other, file] };
                    let mut uses = Uses::decode(&files[0], &files[1], &[9; 16]).unwrap();
                    let i = (at - HEADER) / [2, 8][table];
                    assert!(if table == 0 { uses.types.check(i) } else { uses.globals.check(i) }.is_err());
                }
            }
        }
    }

    #[test]
    fn counts_move_between_graphs_and_write_back_what_changed() {
        let (a, b) = (map(&[FIRST, FIRST + 1]), map(&[FIRST + 1, FIRST + 2]));
        let counts = bald_test_support_par::par(|par| count_types(par, &[a.clone(), b.clone()], 3));
        assert_eq!(counts, [1, 2, 1]);
        let [types, globals] =
            bald_test_support_par::par(|par| encode(par, [7; 16], &counts, &[vec![8, 40], vec![40]], false));
        let mut uses = Uses::decode(&types, &globals, &[7; 16]).unwrap();
        // `a` now names records 1 and 3 (new): record 0 is no one's.
        let a2 = map(&[FIRST + 1, FIRST + 3]);
        let gone = uses.move_types(&a, &a2, 4).unwrap();
        assert_eq!(gone, FxHashSet::from_iter([FIRST]));
        let now: Vec<u16> = (0..4).map(|i| uses.type_count(FIRST + i)).collect();
        assert_eq!(now, [0, 2, 1, 1]);
        assert_eq!(uses.move_globals(&[8, 40], &[40, 96]).unwrap(), [8]);
        // A use no count holds is an inconsistency, not a retirement.
        assert!(uses.move_types(&map(&[FIRST]), &a2, 4).is_err());
        let [type_writes, global_writes] = uses.writes([9; 16]);
        let types2 = apply(types.clone(), &type_writes);
        let globals2 = apply(globals.clone(), &global_writes);
        let [expected, mut expected_globals] =
            bald_test_support_par::par(|par| encode(par, [9; 16], &now, &[vec![40, 40, 96]], false));
        // Offset 8 keeps its entry, at count 0.
        expected_globals.splice(32..32, [8, 0, 0, 0, 0, 0, 0, 0]);
        expected_globals[24] = 3;
        expected_globals.truncate(32 + 3 * 8);
        bald_test_support_par::par(|par| seal(par, &mut expected_globals));
        assert_eq!([types2.clone(), globals2.clone()], [expected, expected_globals]);
        assert!(Uses::decode(&types2, &globals2, &[7; 16]).is_none());
        assert!(Uses::decode(&types2, &globals2, &[9; 16]).is_some());
    }
}
