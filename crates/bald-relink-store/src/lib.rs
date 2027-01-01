//! Indexed derived-result log. Records are checked lazily; publication appends
//! changed payloads and a sealed index. Compaction replaces the file atomically.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_par::Once;
use std::collections::BTreeMap;
use std::fs::{File, OpenOptions};
use std::io::{BufWriter, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::Arc;

type Key = [u8; 16];
pub const LIMIT: usize = 128 << 20;
const ENTRY: usize = 48;
const FOOTER: usize = 32;
const MAX_FILE: usize = 2 * LIMIT;
fn hash(bytes: &[u8]) -> Key {
    twox_hash::XxHash3_128::oneshot(bytes).to_le_bytes()
}
#[derive(Clone, Copy)]
struct Location {
    offset: usize,
    len: usize,
    digest: Key,
}
struct Record {
    key: Key,
    location: Location,
    /// The publication whose link last used the record. The index holds it
    /// above the 32 bits of the length.
    used: u32,
    loaded: Once<Option<Arc<[u8]>>>,
}
impl Record {
    fn age(&self) -> (u32, usize) {
        (self.used, self.location.offset)
    }
}
#[derive(Default)]
pub struct Store {
    records: Vec<Record>,
    mapping: Option<memmap2::Mmap>,
    identity: Option<[u64; 5]>,
}
fn identity(path: &Path) -> Option<[u64; 5]> {
    let (md, id) = bald_input_cache_io::stat_path(path)?;
    Some([id.size, id.mtime_ns, id.inode, id.device, bald_input_name::change_time_ns(&md)])
}
fn read_at(file: &mut File, offset: usize, size: usize) -> Option<Vec<u8>> {
    file.seek(SeekFrom::Start(offset as u64)).ok()?;
    let mut bytes = vec![0; size];
    file.read_exact(&mut bytes).ok()?;
    Some(bytes)
}
const SCAN_STEP: usize = 64 << 10;
fn index_at(file: &mut File, footer: &[u8], end: usize) -> Option<(Vec<u8>, usize)> {
    if footer.get(..8)? != b"BRUSEDAT" {
        return None;
    }
    let len = usize::try_from(Le::read::<u64>(footer, 8)?).ok()?;
    if !(16..=LIMIT).contains(&len) || !(len - 16).is_multiple_of(ENTRY) {
        return None;
    }
    let start = end.checked_sub(FOOTER)?.checked_sub(len)?;
    let index = read_at(file, start, len)?;
    (footer.get(16..)? == hash(&index)).then_some((index, start))
}
/// A complete footer is the publication point. Readers of a partial append
/// recover the last complete index, with a bounded backwards scan on failure.
fn latest_index(file: &mut File, len: usize) -> Option<(Vec<u8>, usize)> {
    if len < FOOTER {
        return None;
    }
    let footer = read_at(file, len - FOOTER, FOOTER)?;
    if let Some(index) = index_at(file, &footer, len) {
        return Some(index);
    }
    let mut end = len;
    loop {
        let start = end.saturating_sub(SCAN_STEP + FOOTER - 1);
        let bytes = read_at(file, start, end - start)?;
        for at in (0..=bytes.len().checked_sub(FOOTER)?).rev() {
            if &bytes[at..at + 8] == b"BRUSEDAT"
                && let Some(index) = index_at(file, &bytes[at..at + FOOTER], start + at + FOOTER)
            {
                return Some(index);
            }
        }
        if start == 0 {
            return None;
        }
        end = start + FOOTER - 1;
    }
}
impl Store {
    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }
    pub fn contains_key(&self, key: &Key) -> bool {
        self.record(key).is_some()
    }
    fn record(&self, key: &Key) -> Option<&Record> {
        self.records.binary_search_by_key(key, |r| r.key).ok().map(|i| &self.records[i])
    }
    pub fn load(&self, key: &Key) -> Option<Arc<[u8]>> {
        let record = self.record(key)?;
        record
            .loaded
            .get_or_init(|| {
                let loc = record.location;
                let mapping = self.mapping.as_ref()?;
                let bytes = mapping.get(loc.offset..loc.offset.checked_add(loc.len)?)?;
                // A large record (a 33 MB export trie) is often out of the
                // cache by the next link: read it whole first, rather than
                // a page at a time under the digest (on rust-analyzer, under
                // memory pressure, 70 ms against 25).
                #[cfg(unix)]
                if loc.len >= 1 << 20 {
                    let _ = mapping.advise_range(memmap2::Advice::WillNeed, loc.offset, loc.len);
                }
                (hash(bytes) == loc.digest).then(|| Arc::from(bytes))
            })
            .clone()
    }
    /// Borrow authenticated history for compaction without materializing an
    /// owned copy. Publications only append to or atomically replace the inode,
    /// so an authenticated mapped prefix stays immutable while it is written.
    fn verified_payload<'a>(&'a self, record: &'a Record) -> Option<&'a [u8]> {
        if let Some(loaded) = record.loaded.get() {
            return loaded.as_deref();
        }
        let loc = record.location;
        let bytes = self.mapping.as_ref()?.get(loc.offset..loc.offset.checked_add(loc.len)?)?;
        (hash(bytes) == loc.digest).then_some(bytes)
    }
    pub fn open(path: &Path, engine: Key) -> Option<Self> {
        let before = identity(path)?;
        let mut file = bald_input_cache_io::open_regular::<false>(path).ok()?;
        let len = usize::try_from(file.metadata().ok()?.len()).ok()?;
        if len > MAX_FILE {
            return None;
        }
        let (index, payload_end) = latest_index(&mut file, len)?;
        if index.get(..16)? != engine {
            return None;
        }
        // SAFETY: publications only append or replace the inode atomically.
        // Every requested range is bounded and sealed independently below.
        let mapping = unsafe { memmap2::Mmap::map(&file).ok()? };
        let mut records: Vec<Record> = Vec::with_capacity((index.len() - 16) / ENTRY);
        let mut budget = 16 + FOOTER;
        for entry in index[16..].as_chunks::<ENTRY>().0 {
            let key = entry[..16].try_into().ok()?;
            let offset = usize::try_from(Le::read::<u64>(entry, 16)?).ok()?;
            let len = Le::read::<u32>(entry, 24)? as usize;
            let used = Le::read::<u32>(entry, 28)?;
            let location = Location { offset, len, digest: entry[32..].try_into().ok()? };
            budget = budget.checked_add(ENTRY)?.checked_add(location.len)?;
            if location.len == 0
                || budget > LIMIT
                || location.offset.checked_add(location.len)? > payload_end
                || records.last().is_some_and(|r| r.key >= key)
            {
                return None;
            }
            records.push(Record { key, location, used, loaded: Once::new() });
        }
        // A concurrent append can change mtime/size without invalidating our
        // immutable prefix; only permit the no-write shortcut if unchanged.
        let id = (Some(before) == identity(path)).then_some(before);
        Some(Self { records, mapping: Some(mapping), identity: id })
    }
    /// The age of the oldest record that `room` bytes of history hold: those
    /// `current` lacks, the last used first. `None` keeps none.
    fn history_start(&self, current: &BTreeMap<Key, &[u8]>, room: usize) -> Option<(u32, usize)> {
        let cost = |record: &Record| ENTRY + record.location.len;
        if room == 0 {
            return None;
        }
        if self.records.iter().map(cost).sum::<usize>() <= room {
            return Some((0, 0));
        }
        let mut old: Vec<&Record> = self.records.iter().filter(|record| !current.contains_key(&record.key)).collect();
        old.sort_unstable_by_key(|record| std::cmp::Reverse(record.age()));
        let mut left = room;
        let mut start = None;
        for record in old {
            let Some(rest) = left.checked_sub(cost(record)) else {
                break;
            };
            left = rest;
            start = Some(record.age());
        }
        start
    }
    /// A failed try-lock skips optional cache publication without delaying the
    /// caller's output commit. No unchanged payload is rewritten on append.
    ///
    /// Keep up to `history` bytes of the records that `current` lacks, the
    /// last used first. A link that is edited over and over leaves records
    /// that no later link asks for, and each publication writes the index of
    /// all that are kept.
    pub fn publish(&self, path: &Path, engine: Key, current: BTreeMap<Key, &[u8]>, history: usize) -> Option<usize> {
        if current.is_empty() && self.records.is_empty() {
            return Some(0);
        }
        if (history != 0 || current.len() == self.records.len())
            && self.identity.is_some()
            && self.identity == identity(path)
            && current.iter().all(|(key, bytes)| same(self.record(key), bytes))
        {
            return Some(self.records.iter().map(|r| ENTRY + r.location.len).sum());
        }
        let mut existing =
            self.mapping.as_ref().and_then(|_| OpenOptions::new().read(true).write(true).open(path).ok());
        if let Some(file) = &existing {
            file.try_lock().ok()?;
        }
        let disk_size = existing.as_ref().and_then(|file| usize::try_from(file.metadata().ok()?.len()).ok());
        let disk_identity = existing.as_ref().and_then(bald_input_cache_io::stat_file);
        let same_inode =
            self.identity.zip(disk_identity).is_some_and(|(old, new)| old[2] == new.inode && old[3] == new.device);
        let mut size = current.values().try_fold(16 + FOOTER, |total, bytes| total.checked_add(ENTRY + bytes.len()))?;
        if size > LIMIT {
            return None;
        }
        let since = self.history_start(&current, history.min(LIMIT - size));
        let mut selected = Vec::with_capacity(current.len() + since.map_or(0, |_| self.records.len()));
        let mut previous = self.records.iter().peekable();
        let keep = |record: &Record, size: &mut usize| {
            let kept = since.is_some_and(|since| record.age() >= since);
            if kept {
                *size += ENTRY + record.location.len;
            }
            kept
        };
        for (key, bytes) in current {
            while previous.peek().is_some_and(|r| r.key < key) {
                let record = previous.next()?;
                if keep(record, &mut size) {
                    selected.push((record.key, None, Some(record)));
                }
            }
            let old = if previous.peek().is_some_and(|r| r.key == key) { previous.next() } else { None };
            if !bytes.is_empty() {
                selected.push((key, Some(bytes), old));
            }
        }
        for record in previous {
            if keep(record, &mut size) {
                selected.push((record.key, None, Some(record)));
            }
        }
        let missing: usize = selected
            .iter()
            .filter(|(_, bytes, old)| old.is_none() || bytes.is_some_and(|b| !same(*old, b)))
            .map(|(_, bytes, old)| bytes.map_or_else(|| old.unwrap().location.len, <[u8]>::len))
            .sum();
        let index_size = 16 + selected.len() * ENTRY + FOOTER;
        let now = self.records.iter().map(|record| record.used).max().map_or(0, |last| last.saturating_add(1));
        let append = same_inode
            && disk_size.is_some_and(|len| len.saturating_add(missing).saturating_add(index_size) <= 2 * size);
        let write = |file: &mut File| -> std::io::Result<usize> {
            let mut out = BufWriter::with_capacity(64 << 10, file);
            let mut offset = if append { disk_size.unwrap() } else { 0 };
            let mut index = Vec::with_capacity(index_size);
            index.extend_from_slice(&engine);
            let mut retained = 0;
            for &(key, bytes, old) in &selected {
                // What this link used is newer than all history.
                let used = if bytes.is_some() { now } else { old.map_or(now, |old| old.used) };
                let location = if append
                    && (bytes.is_none() || bytes.is_some_and(|b| same(old, b)))
                    && let Some(old) = old
                {
                    old.location
                } else {
                    let (bytes, sealed) = if let Some(bytes) = bytes {
                        (bytes, None)
                    } else {
                        let old = old.unwrap();
                        let Some(bytes) = self.verified_payload(old) else {
                            continue;
                        };
                        (bytes, Some(old.location.digest))
                    };
                    out.write_all(bytes)?;
                    // History was authenticated above (or by its owned
                    // load). Fresh payloads still need their own seal.
                    let digest = sealed.unwrap_or_else(|| hash(bytes));
                    let location = Location { offset, len: bytes.len(), digest };
                    offset += bytes.len();
                    location
                };
                retained += ENTRY + location.len;
                index.extend_from_slice(&key);
                index.extend_from_slice(&(location.offset as u64).to_le_bytes());
                index.extend_from_slice(&(location.len as u32).to_le_bytes());
                index.extend_from_slice(&used.to_le_bytes());
                index.extend_from_slice(&location.digest);
            }
            let digest = hash(&index);
            out.write_all(&index)?;
            out.write_all(b"BRUSEDAT")?;
            out.write_all(&(index.len() as u64).to_le_bytes())?;
            out.write_all(&digest)?;
            out.flush()?;
            Ok(retained)
        };
        if append {
            let file = existing.as_mut()?;
            file.seek(SeekFrom::End(0)).ok()?;
            write(file).ok()
        } else {
            let mut retained = 0;
            bald_output_side::save_with(path, |file| {
                retained = write(file)?;
                Ok(())
            })
            .ok()?;
            Some(retained)
        }
    }
}
fn same(record: Option<&Record>, bytes: &[u8]) -> bool {
    record.and_then(|r| r.loaded.get()).and_then(Option::as_ref).is_some_and(|old| std::ptr::eq(old.as_ref(), bytes))
}
#[cfg(test)]
mod tests;
