//! Where a full `--incremental` link put each object's zero-filled
//! sections, kept beside the cache for the re-placing patch.
//!
//! A section with bytes is where the cache's record of the copy says. A
//! zero-filled one has no copy, and the image shows only where its named
//! symbols are: not where the section starts, nor how far it runs past
//! the last of them. A patch could then not tell that a changed object's
//! `.bss` still fits where it was, and moved it, with every object that
//! names what is in it (an object compiled without a section for each
//! variable has them all in one). The link notes each one's place here.

pub mod ranges;

use bald_par::Mutex;
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

const MAGIC: &[u8; 8] = b"BALDZERO";
const ENTRY: usize = 24;

/// One zero-filled section: the object (by the first of its local symbols'
/// `.symtab` entries), the section's index in it, its address and its size.
pub type Placed = (u32, u32, u64, u64);

/// Set in the index of a thread-local section, whose address is its place
/// in the template every thread's block is made from: sections after the
/// template in memory have the same addresses.
pub const THREAD_LOCAL: u32 = 1 << 31;

/// The owner of the entries that say which initializers have a priority:
/// (0, address, [`priority`]), whichever object each is of.
pub const PRIORITIES: u32 = u32::MAX;

/// A priority's name that [`priority`] cannot tell from others.
pub const UNTOLD: u64 = u64::MAX;

/// What the name of an initializer section adds to that of the array
/// `plain` it goes in, `.00099` of `.init_array.00099`: 0 for nothing, and
/// for up to seven bytes a number that no other name has.
pub fn priority(name: &[u8], plain: &[u8]) -> u64 {
    let Some(added) = name.strip_prefix(plain).filter(|added| added.len() < 8 && !added.contains(&0)) else {
        return UNTOLD;
    };
    let mut bytes = [0; 8];
    bytes[..added.len()].copy_from_slice(added);
    u64::from_le_bytes(bytes)
}

#[test]
fn a_priority_is_told_by_its_whole_name() {
    let of = |name: &str| priority(name.as_bytes(), b".init_array");
    assert_eq!(of(".init_array"), 0);
    let names = [".init_array.1", ".init_array.00099", ".init_array.00100", ".init_array.0", ".init_array.first"];
    for (i, a) in names.iter().enumerate() {
        assert!(of(a) != 0 && of(a) != UNTOLD);
        assert!(names[..i].iter().all(|b| of(a) != of(b)));
    }
    for name in [".init_array.initially", ".ctors.00099", ".init_array.1\0", ""] {
        assert_eq!(of(name), UNTOLD);
    }
}

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".elf-zeroed")
}

/// Leave `sections` beside `cache` for the link that records `generation`.
pub fn write(cache: &Path, generation: [u8; 16], sections: &[Placed]) {
    let path = path(cache);
    let mut record = MAGIC.to_vec();
    record.extend_from_slice(&generation);
    for &(owner, section, address, size) in sections {
        record.extend_from_slice(&owner.to_le_bytes());
        record.extend_from_slice(&section.to_le_bytes());
        record.extend_from_slice(&address.to_le_bytes());
        record.extend_from_slice(&size.to_le_bytes());
    }
    // A patch binds to the addresses noted here: the record ends in a
    // checksum, and one damaged on disk is read as none.
    record.extend_from_slice(&bald_input_cache_check::blob_check(&record).to_le_bytes());
    bald_input_cache_io::write_side_record(&path, record);
}

/// Each object's zero-filled sections: (section, address, size), by owner.
pub type Zeroed = FxHashMap<u32, Vec<(u32, u64, u64)>>;

/// What the full link whose cache has `generation` left; `None` if it left
/// nothing that reads as its record.
pub(crate) fn read(cache: &Path, generation: &[u8; 16]) -> Option<Zeroed> {
    let record = bald_input_cache_io::read_regular(&path(cache)).ok()?;
    let (record, check) = record.split_at_checked(record.len().checked_sub(4)?)?;
    (bald_input_cache_check::blob_check(record).to_le_bytes() == *check).then_some(())?;
    let entries = record.strip_prefix(MAGIC)?.strip_prefix(generation)?;
    let (entries, rest) = entries.as_chunks::<ENTRY>();
    rest.is_empty().then_some(())?;
    let mut zeroed = Zeroed::default();
    for entry in entries {
        let word = |at: usize| u32::from_le_bytes(entry[at..at + 4].try_into().unwrap_or_default());
        let long = |at: usize| u64::from_le_bytes(entry[at..at + 8].try_into().unwrap_or_default());
        zeroed.entry(word(0)).or_default().push((word(4), long(8), long(16)));
    }
    Some(zeroed)
}

/// The records the links of this process have read, by generation: what
/// finds where an object was has the cache's records, and not its path.
static READ: Mutex<Vec<Generation>> = Mutex::new(Vec::new());

/// A cache generation, and its record if it has one.
type Generation = ([u8; 16], Option<Arc<Zeroed>>);

/// Read the record beside `cache` for [`of`] to answer from.
pub fn load(cache: &Path, generation: &[u8; 16]) {
    remember(generation, read(cache, generation));
}

/// Register the snapshot's table, including an empty one, for its own generation.
///
/// ```compile_fail,E0061
/// fn mix(snapshot: bald_elf_replace_room::TableSnapshot<'_>, other: &[u8; 16]) {
///     bald_elf_replace_zeroed::load_with_empty(snapshot, other);
/// }
/// ```
#[inline]
pub fn load_with_empty(snapshot: bald_elf_replace_room::TableSnapshot<'_>) {
    let (generation, cache) = snapshot.zeroed_source();
    let record = match cache {
        Some(cache) => read(cache, generation),
        None => Some(Zeroed::default()),
    };
    remember(generation, record);
}

fn remember(generation: &[u8; 16], record: Option<Zeroed>) {
    let record = record.map(Arc::new);
    READ.with(|read| {
        read.retain(|(of, _)| of != generation);
        read.push((*generation, record));
    });
}

/// The record [`load`] or [`load_with_empty`] registered for `generation`, if known.
pub fn of(generation: &[u8; 16]) -> Option<Arc<Zeroed>> {
    READ.with(|read| read.iter().find(|(of, _)| of == generation).and_then(|(_, record)| record.clone()))
}

#[cfg(test)]
mod tests {
    use super::{load, load_with_empty, of, read, write};

    #[test]
    fn empty_and_populated_tables_keep_their_own_generation() {
        use bald_elf_replace_room::{EmptyTables, NoZeroed, Room, snapshot, write_with_tables};

        let directory = tempfile::tempdir().unwrap();
        let a = directory.path().join("a.cache");
        let b = directory.path().join("b.cache");
        let empty = EmptyTables { zeroed: Some(NoZeroed), ..EmptyTables::default() };
        write_with_tables(&a, [3; 16], Room::default(), empty);
        let first = snapshot(&a, &[3; 16]).1;
        write(&b, [4; 16], &[(7, 3, 0x4000, 0x80)]);
        let second = snapshot(&b, &[4; 16]).1;
        load_with_empty(second);
        load_with_empty(first);
        assert!(of(&[3; 16]).unwrap().is_empty());
        assert_eq!(of(&[4; 16]).unwrap()[&7], [(3, 0x4000, 0x80)]);

        // A stale certificate cannot turn a missing table into an empty one.
        load_with_empty(snapshot(&a, &[5; 16]).1);
        assert!(of(&[5; 16]).is_none());
        // Unconditional loads still consult the side file.
        load(&a, &[3; 16]);
        assert!(of(&[3; 16]).is_none());
        assert_eq!(of(&[4; 16]).unwrap()[&7], [(3, 0x4000, 0x80)]);
    }

    #[test]
    fn the_record_is_read_by_the_link_that_left_it() {
        let directory = tempfile::tempdir().unwrap();
        let cache = directory.path().join("out.bald-cache");
        assert!(read(&cache, &[1; 16]).is_none());
        write(&cache, [1; 16], &[(7, 3, 0x4000, 0x80), (7, 9, 0x4100, 8), (40, 2, 0x5000, 1)]);
        let zeroed = read(&cache, &[1; 16]).unwrap();
        assert_eq!(zeroed[&7], [(3, 0x4000, 0x80), (9, 0x4100, 8)]);
        assert_eq!(zeroed[&40], [(2, 0x5000, 1)]);
        assert!(read(&cache, &[2; 16]).is_none());
        // A record damaged on disk is no record.
        let whole = std::fs::read(super::path(&cache)).unwrap();
        for at in 0..whole.len() {
            let mut damaged = whole.clone();
            damaged[at] ^= 4;
            std::fs::write(super::path(&cache), &damaged).unwrap();
            assert!(read(&cache, &[1; 16]).is_none(), "byte {at}");
        }
        std::fs::write(super::path(&cache), &whole).unwrap();
        // Asked for by generation once loaded, and by no other.
        assert!(of(&[1; 16]).is_none());
        load(&cache, &[1; 16]);
        assert_eq!(of(&[1; 16]).unwrap()[&40], [(2, 0x5000, 1)]);
        load(&cache, &[2; 16]);
        assert!(of(&[2; 16]).is_none());
    }
}
