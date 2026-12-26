//! What keeps a link's tables as they are, kept beside the cache for the
//! re-placing patch.
//!
//! A link that collects unused sections keeps a table's member (a section
//! whose name is an identifier, which the program finds between
//! `__start_` and `__stop_`, or one with `SHF_LINK_ORDER`) only while
//! something live refers to it. An edit elsewhere can take the last such
//! reference away, and a full link would then leave the member out. So a
//! full link records, for each member, one chain of references from a
//! root that kept it: while no object on a chain changes, the chain holds
//! and the member stays.

use bald_binary_read::endian::{ByteOrder, Le};
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"BALDKEPT";

/// One full link's chains.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Kept {
    /// The addresses (start, size) of the sections on a chain, sorted.
    ranges: Vec<(u64, u64)>,
    /// Objects on a chain by a section with no address of its own (one the
    /// link folded into another, or an empty one), or by none of their
    /// sections: each by the first `.symtab` entry of its local symbols.
    owners: Vec<u32>,
    /// Where each table the chains are for starts, sorted: a table the
    /// image has that is not among them was not looked at.
    tables: Vec<u64>,
}

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".elf-kept")
}

impl Kept {
    pub fn new(mut ranges: Vec<(u64, u64)>, mut owners: Vec<u32>, mut tables: Vec<u64>) -> Self {
        ranges.sort_unstable();
        ranges.dedup();
        owners.sort_unstable();
        owners.dedup();
        tables.sort_unstable();
        tables.dedup();
        Self { ranges, owners, tables }
    }

    /// Whether the chains are for the table at `address`, among others.
    pub fn covers(&self, address: u64) -> bool {
        self.tables.binary_search(&address).is_ok()
    }

    /// Whether the addresses hold a section on a chain.
    pub fn holds(&self, start: u64, size: u64) -> bool {
        let end = start.saturating_add(size.max(1));
        self.ranges.iter().any(|&(at, length)| at < end && start < at.saturating_add(length.max(1)))
    }

    /// Whether the object whose local symbols start at `.symtab` entry
    /// `owner` is on a chain.
    pub fn owns(&self, owner: u32) -> bool {
        self.owners.binary_search(&owner).is_ok()
    }

    fn encode(&self, generation: [u8; 16]) -> Vec<u8> {
        let mut bytes = MAGIC.to_vec();
        bytes.extend_from_slice(&generation);
        bytes.extend_from_slice(&(self.ranges.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.owners.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.tables.len() as u64).to_le_bytes());
        for &(start, size) in &self.ranges {
            bytes.extend_from_slice(&start.to_le_bytes());
            bytes.extend_from_slice(&size.to_le_bytes());
        }
        for table in &self.tables {
            bytes.extend_from_slice(&table.to_le_bytes());
        }
        for owner in &self.owners {
            bytes.extend_from_slice(&owner.to_le_bytes());
        }
        let check = bald_input_cache_check::blob_check(&bytes);
        bytes.extend_from_slice(&check.to_le_bytes());
        bytes
    }

    fn decode(bytes: &[u8], generation: &[u8; 16]) -> Option<Self> {
        let (bytes, check) = bytes.split_last_chunk::<4>()?;
        if bald_input_cache_check::blob_check(bytes).to_le_bytes() != *check {
            return None;
        }
        let word = |at: usize| Le::read::<u64>(bytes, at);
        if bytes.get(..8)? != MAGIC || bytes.get(8..24)? != generation {
            return None;
        }
        let count = |at: usize| usize::try_from(word(at)?).ok();
        let (ranges, owners, tables) = (count(24)?, count(32)?, count(40)?);
        let tabled = 48usize.checked_add(ranges.checked_mul(16)?)?;
        let at = tabled.checked_add(tables.checked_mul(8)?)?;
        let owned = bytes.get(at..)?.as_chunks::<4>();
        if owned.0.len() != owners || !owned.1.is_empty() {
            return None;
        }
        let ranges = (0..ranges).map(|i| Some((word(48 + i * 16)?, word(56 + i * 16)?))).collect::<Option<_>>()?;
        let tables = (0..tables).map(|i| word(tabled + i * 8)).collect::<Option<_>>()?;
        Some(Self { ranges, owners: owned.0.iter().map(|word| u32::from_le_bytes(*word)).collect(), tables })
    }

    /// Leave the chains of the full link that records `generation` beside
    /// `cache`; `None` (a link with no table, or one whose chains are not
    /// all known) leaves no record, and a patch of a table's image links
    /// in full.
    pub fn write(kept: Option<&Self>, cache: &Path, generation: [u8; 16]) {
        let path = path(cache);
        let Some(kept) = kept else {
            let _ = std::fs::remove_file(&path);
            return;
        };
        bald_input_cache_io::write_side_record(&path, kept.encode(generation));
    }

    /// Consult the room record from the same cache and generation as the chains.
    ///
    /// ```compile_fail,E0061
    /// fn mix(snapshot: bald_elf_replace_room::TableSnapshot<'_>, other: &[u8; 16]) {
    ///     bald_elf_replace_kept::Kept::read_with_empty(snapshot, other);
    /// }
    /// ```
    #[inline]
    pub fn read_with_empty(snapshot: bald_elf_replace_room::TableSnapshot<'_>) -> Option<Self> {
        let Some((cache, generation)) = snapshot.kept_source() else {
            return Some(Self::default());
        };
        Self::read(cache, generation)
    }

    /// The chains of the full link whose cache has `generation`, if it
    /// left any.
    pub fn read(cache: &Path, generation: &[u8; 16]) -> Option<Self> {
        Self::decode(&bald_input_cache_io::read_regular(&path(cache)).ok()?, generation)
    }
}

#[cfg(test)]
mod tests {
    use super::Kept;

    #[test]
    fn only_a_matching_snapshot_can_skip_the_chains() {
        use bald_elf_replace_room::{EmptyTables, NoKept, Room, snapshot, write_with_tables};

        let directory = tempfile::tempdir().unwrap();
        let a = directory.path().join("a.cache");
        let b = directory.path().join("b.cache");
        let chains = Kept::new(vec![(100, 8)], vec![7], vec![200]);
        let empty = EmptyTables { kept: Some(NoKept), ..EmptyTables::default() };
        write_with_tables(&a, [1; 16], Room::default(), empty);
        let first = snapshot(&a, &[1; 16]).1;
        assert_eq!(Kept::read_with_empty(snapshot(&b, &[2; 16]).1), None);

        // A stale certificate for b must not suppress the new generation's chains.
        write_with_tables(&b, [1; 16], Room::default(), empty);
        Kept::write(Some(&chains), &b, [2; 16]);
        let second = snapshot(&b, &[2; 16]).1;
        assert_eq!(Kept::read_with_empty(first), Some(Kept::default()));
        assert_eq!(Kept::read_with_empty(second), Some(chains));
        assert_eq!(Kept::read_with_empty(first), Some(Kept::default()));
    }

    #[test]
    fn chains_round_trip_and_answer_for_addresses_and_objects() {
        let kept = Kept::new(vec![(400, 16), (100, 8), (100, 8), (500, 0)], vec![9, 3, 3], vec![70, 50, 70]);
        assert_eq!((kept.ranges.len(), kept.owners.len()), (3, 2));
        assert!(kept.holds(96, 8) && kept.holds(107, 1) && kept.holds(0, 1000) && kept.holds(500, 0));
        assert!(!kept.holds(108, 8) && !kept.holds(92, 8) && !kept.holds(416, 4));
        assert!(kept.owns(3) && !kept.owns(4) && kept.covers(50) && !kept.covers(60));
        let directory = tempfile::tempdir().unwrap();
        let cache = directory.path().join("out.bald-cache");
        assert_eq!(Kept::read(&cache, &[1; 16]), None);
        Kept::write(Some(&kept), &cache, [1; 16]);
        assert_eq!(Kept::read(&cache, &[1; 16]), Some(kept));
        assert_eq!(Kept::read(&cache, &[2; 16]), None);
        let whole = std::fs::read(super::path(&cache)).unwrap();
        for at in 0..whole.len() {
            let mut damaged = whole.clone();
            damaged[at] ^= 4;
            std::fs::write(super::path(&cache), &damaged).unwrap();
            assert_eq!(Kept::read(&cache, &[1; 16]), None, "byte {at}");
        }
        Kept::write(None, &cache, [1; 16]);
        assert_eq!(Kept::read(&cache, &[1; 16]), None);
    }
}
