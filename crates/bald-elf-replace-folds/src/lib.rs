//! What identical code folding did in a full link, kept beside the cache
//! for the re-placing patch.
//!
//! A folded section has no bytes of its own in the image: its symbols are
//! at its representative's. The image does not say which sections those
//! are, and a patch that rewrote or freed a representative would change
//! what every section folded into it is. So a full link under `--icf`
//! records the representatives' places and the folded sections' symbols.

use bald_binary_read::endian::{ByteOrder, Le};
use rustc_hash::FxHashSet;
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"BALDFOLD";
/// The bytes of one name's record.
const RECORD: usize = 48;

/// One full link's folds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Folds {
    /// The file extents (offset, size) that sections were folded into,
    /// sorted: the bytes there are other sections' too.
    held: Vec<(u64, u64)>,
    /// The `.symtab` entries of the symbols folded sections define, sorted.
    folded: Vec<u32>,
    /// The global symbols folded sections define, which a full link leaves
    /// out of `.symtab`, sorted by the hashes of their names.
    pub names: Vec<Named>,
}

/// A name by its length and two hashes of it. A large link folds hundreds
/// of thousands of sections, whose names are 150 bytes each: the record
/// keeps 20 bytes of each, and a patch reads it without a name to allocate.
pub type Key = (u64, u64, u32);

/// The key of `name`, the same in every run of one build of the linker,
/// which is all that reads a record it wrote.
pub fn key(name: &[u8]) -> Key {
    use std::hash::Hasher;
    let hash = |salt: u8| {
        let mut hasher = std::hash::DefaultHasher::new();
        hasher.write_u8(salt);
        hasher.write(name);
        hasher.finish()
    };
    (hash(0), hash(1), name.len() as u32)
}

/// A global a folded section defines: where it is (in the section its own
/// was folded into), and which object defines it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Named {
    pub key: Key,
    pub address: u64,
    pub size: u64,
    /// `st_info` and `st_other`.
    pub info: u8,
    pub other: u8,
    /// The first `.symtab` entry of its object's local symbols, which
    /// tells the object; `u32::MAX` for an object that has none.
    pub owner: u32,
}

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".elf-folds")
}

impl Folds {
    pub fn new(mut held: Vec<(u64, u64)>, mut folded: Vec<u32>, mut names: Vec<Named>) -> Self {
        held.sort_unstable();
        held.dedup();
        folded.sort_unstable();
        folded.dedup();
        names.sort_unstable();
        names.dedup_by(|a, b| a.key == b.key);
        Self { held, folded, names }
    }

    /// The global of that name a folded section defines.
    pub fn named(&self, name: &[u8]) -> Option<&Named> {
        let at = self.names.binary_search_by_key(&key(name), |named| named.key).ok()?;
        self.names.get(at)
    }

    /// The globals the object whose local symbols start at `.symtab` entry
    /// `owner` defines in folded sections.
    pub fn of(&self, owner: u32) -> impl Iterator<Item = &Named> {
        self.names.iter().filter(move |named| named.owner == owner && owner != u32::MAX)
    }

    /// Forget the names of the objects of `again`, each told as in [`Named`]: a patch has laid them out again, and says
    /// where their names are. Of an object without local symbols nothing tells which one it is.
    pub fn retain_unchanged(&mut self, again: &FxHashSet<u32>) {
        self.names.retain(|named| !again.contains(&named.owner));
    }

    /// Whether the extent takes part in a fold: it overlaps one that
    /// sections were folded into.
    pub fn holds(&self, offset: u64, size: u64) -> bool {
        let after = self.held.partition_point(|&(at, _)| at < offset.saturating_add(size.max(1)));
        self.held[..after].iter().rev().take_while(|&&(at, len)| at.saturating_add(len.max(1)) > offset).count() != 0
    }

    /// Whether the `.symtab` entry is a folded section's symbol.
    pub fn folded(&self, symbol: u32) -> bool {
        self.folded.binary_search(&symbol).is_ok()
    }

    fn encode(&self, generation: [u8; 16]) -> Vec<u8> {
        let size = 52 + self.held.len() * 16 + self.folded.len() * 4 + self.names.len() * RECORD;
        let mut bytes = Vec::with_capacity(size);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&generation);
        bytes.extend_from_slice(&(self.held.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.folded.len() as u64).to_le_bytes());
        for &(offset, size) in &self.held {
            bytes.extend_from_slice(&offset.to_le_bytes());
            bytes.extend_from_slice(&size.to_le_bytes());
        }
        for symbol in &self.folded {
            bytes.extend_from_slice(&symbol.to_le_bytes());
        }
        bytes.extend_from_slice(&(self.names.len() as u64).to_le_bytes());
        for named in &self.names {
            for word in [named.key.0, named.key.1, named.address, named.size] {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
            bytes.extend_from_slice(&named.key.2.to_le_bytes());
            bytes.extend_from_slice(&named.owner.to_le_bytes());
            bytes.extend_from_slice(&[named.info, named.other, 0, 0, 0, 0, 0, 0]);
        }
        let check = bald_input_cache_check::blob_check(&bytes);
        bytes.extend_from_slice(&check.to_le_bytes());
        bytes
    }

    fn decode(par: &bald_par::Par, bytes: &[u8], generation: &[u8; 16]) -> Option<Self> {
        let (bytes, check) = bytes.split_last_chunk::<4>()?;
        let word = |at: usize| Le::read::<u64>(bytes, at);
        if bytes.get(..8)? != MAGIC || bytes.get(8..24)? != generation {
            return None;
        }
        // A fold missing from the record would let the patch write over a
        // function another symbol still names.
        if bald_input_cache_check::blob_check(bytes).to_le_bytes() != *check {
            return None;
        }
        let (held, folded) = (usize::try_from(word(24)?).ok()?, usize::try_from(word(32)?).ok()?);
        let symbols = 40usize.checked_add(held.checked_mul(16)?)?;
        let mut at = symbols.checked_add(folded.checked_mul(4)?)?;
        let folded_bytes = bytes.get(symbols..at)?;
        let held = (0..held).map(|i| Some((word(40 + i * 16)?, word(48 + i * 16)?))).collect::<Option<_>>()?;
        let folded = folded_bytes.as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect();
        let count = usize::try_from(word(at)?).ok()?;
        at += 8;
        let records = bytes.get(at..)?.as_chunks::<RECORD>();
        if records.0.len() != count || !records.1.is_empty() {
            return None;
        }
        let half = |record: &[u8; RECORD], at: usize| u32::from_le_bytes([0, 1, 2, 3].map(|i| record[at + i]));
        let whole =
            |record: &[u8; RECORD], at: usize| u64::from(half(record, at)) | u64::from(half(record, at + 4)) << 32;
        let named = |record: &[u8; RECORD]| Named {
            key: (whole(record, 0), whole(record, 8), half(record, 32)),
            address: whole(record, 16),
            size: whole(record, 24),
            info: record[40],
            other: record[41],
            owner: half(record, 36),
        };
        // A large link's record is tens of megabytes.
        let names = if count < 1 << 14 {
            records.0.iter().map(named).collect()
        } else {
            use rayon::iter::ParallelIterator as _;
            par.iter(records.0).map(named).collect()
        };
        Some(Self { held, folded, names })
    }

    /// Leave the folds of the full link that records `generation` beside
    /// `cache`, or none where it folded nothing.
    pub fn write(&self, cache: &Path, generation: [u8; 16]) {
        let path = path(cache);
        if self.held.is_empty() && self.folded.is_empty() && self.names.is_empty() {
            let _ = std::fs::remove_file(&path);
            return;
        }
        bald_input_cache_io::write_side_record(&path, self.encode(generation));
    }

    /// The folds of the full link whose cache has `generation`. A link
    /// that folded nothing left none; `Err` if what is there is another
    /// link's or unreadable.
    pub fn read(par: &bald_par::Par, cache: &Path, generation: &[u8; 16]) -> Result<Option<Self>, String> {
        let file = match bald_input_cache_io::open_regular::<false>(&path(cache)) {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(_) => return Err("the fold record is unreadable".into()),
        };
        // SAFETY: a link replaces the record by renaming a new file over
        // it, so the bytes mapped here stay those of the file opened.
        let bytes = unsafe { memmap2::Mmap::map(&file) }.map_err(|_| "the fold record is unreadable")?;
        Self::decode(par, &bytes, generation).map(Some).ok_or_else(|| "the fold record is another link's".into())
    }
}

#[cfg(test)]
mod tests {
    use super::{Folds, Named, key};

    #[test]
    fn folds_round_trip_and_answer_for_extents_and_symbols() {
        let named =
            |name: &[u8], owner| Named { key: key(name), address: 0x1000, size: 8, info: 0x12, other: 0, owner };
        let names = vec![named(b"second", 7), named(b"first", 4), named(b"third", u32::MAX)];
        let folds = Folds::new(vec![(400, 16), (100, 8), (100, 8)], vec![9, 3, 3], names);
        assert_eq!(folds.named(b"first").map(|named| named.owner), Some(4));
        assert!(folds.named(b"fourth").is_none());
        assert_eq!(folds.of(7).count(), 1);
        assert_eq!(folds.of(u32::MAX).count(), 0);
        assert_eq!((folds.held.len(), folds.folded.len()), (2, 2));
        assert!(folds.holds(96, 8) && folds.holds(107, 1) && folds.holds(0, 1000));
        assert!(!folds.holds(108, 8) && !folds.holds(92, 8) && !folds.holds(416, 4));
        assert!(folds.folded(3) && !folds.folded(4));
        let directory = tempfile::tempdir().unwrap();
        let cache = directory.path().join("out.bald-cache");
        assert_eq!(bald_test_support_par::par(|par| Folds::read(par, &cache, &[1; 16])), Ok(None));
        folds.write(&cache, [1; 16]);
        assert_eq!(bald_test_support_par::par(|par| Folds::read(par, &cache, &[1; 16])), Ok(Some(folds)));
        assert!(bald_test_support_par::par(|par| Folds::read(par, &cache, &[2; 16])).is_err());
        let whole = std::fs::read(super::path(&cache)).unwrap();
        for at in 0..whole.len() {
            let mut damaged = whole.clone();
            damaged[at] ^= 4;
            std::fs::write(super::path(&cache), &damaged).unwrap();
            assert!(bald_test_support_par::par(|par| Folds::read(par, &cache, &[1; 16])).is_err(), "byte {at}");
        }
        Folds::default().write(&cache, [1; 16]);
        assert_eq!(bald_test_support_par::par(|par| Folds::read(par, &cache, &[1; 16])), Ok(None));
    }
}
