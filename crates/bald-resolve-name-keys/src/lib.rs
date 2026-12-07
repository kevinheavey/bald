//! The archive-name table and the keys its final selection resolved each
//! lazy member's global rows to, handed from extraction to resolution
//! through link storage. Resolution then numbers names by key, and takes a
//! member global's key instead of hashing its name again.
use bald_input_storage::LinkStorage;
use bald_resolve_lazy_table::{EntryRef, LazyTable};
use bald_resolve_names::KeyTable;
use bald_resolve_occ::{FileOccurrences, Occ};

// `Option<EntryRef>` is one nonzero word: published rows are plain words.
const _: [(); std::mem::size_of::<usize>()] = [(); std::mem::size_of::<Option<EntryRef<'_>>>()];

/// Publish the final selection's table, which `storage` retains, in place
/// of anything published before.
pub fn publish_table(storage: &LinkStorage, table: LazyTable) -> &LazyTable {
    let table = storage.retain(table);
    publish_key_table(storage, table);
    table
}

/// Publish `table`, which `storage` retains, as the link's name-key table
/// in place of anything published before.
pub fn publish_key_table<'link>(storage: &'link LinkStorage, table: &'link dyn KeyTable) {
    // SAFETY: only the lifetime changes; `table` borrows from `storage`,
    // and `table()` hands it out for no longer than `storage` lives.
    let table: &'static dyn KeyTable = unsafe { std::mem::transmute::<&'link dyn KeyTable, _>(table) };
    let holder: &&'static dyn KeyTable = storage.retain(table);
    let mut keys = storage.name_key_state();
    keys.members.clear();
    keys.occurrences.clear();
    keys.key_bound = 0;
    keys.table = std::ptr::from_ref(holder) as usize;
}

/// Publish the occurrence tables the published table numbered itself, each
/// under its input's global-metadata address, for resolution to adopt
/// (`KeyTable::adopted_key` gives their keys).
pub fn publish_occurrences<'link>(storage: &'link LinkStorage, inputs: &[(usize, FileOccurrences<'link>)]) {
    let mut keys = storage.name_key_state();
    keys.occurrences.clear();
    keys.occurrences.reserve(inputs.len());
    for &(metadata, (occurrences, offsets)) in inputs {
        keys.occurrences.insert(
            metadata,
            (occurrences.as_ptr() as usize, occurrences.len(), std::ptr::from_ref(offsets) as usize),
        );
    }
}

/// Each `(metadata address, row count)`'s published occurrence table, if
/// one covers exactly that many rows.
pub fn occurrences<'link>(
    storage: &'link LinkStorage,
    metadata: impl Iterator<Item = (usize, usize)>,
) -> Vec<Option<FileOccurrences<'link>>> {
    let keys = storage.name_key_state();
    metadata
        .map(|(address, count)| {
            let &(occurrences, len, offsets) = keys.occurrences.get(&address).filter(|entry| entry.1 == count)?;
            // SAFETY: `publish_occurrences` stored a table `storage` retains.
            Some(unsafe {
                (
                    std::slice::from_raw_parts(occurrences as *const Occ, len),
                    &*(offsets as *const [u32; bald_input_types::NAME_SHARDS + 1]),
                )
            })
        })
        .collect()
}

/// An extraction's table: the link's once published, else its own.
pub enum Kept<'link> {
    Owned(Box<LazyTable>),
    Published(&'link LazyTable),
}

impl std::ops::Deref for Kept<'_> {
    type Target = LazyTable;
    fn deref(&self) -> &LazyTable {
        match self {
            Self::Owned(table) => table,
            Self::Published(table) => table,
        }
    }
}

/// `table`, published (`publish_table`) when it is a link's final one.
pub fn keep(storage: &LinkStorage, table: LazyTable, publish: bool) -> Kept<'_> {
    if publish { Kept::Published(publish_table(storage, table)) } else { Kept::Owned(Box::new(table)) }
}

/// The published table, if any.
pub fn table(storage: &LinkStorage) -> Option<&dyn KeyTable> {
    let address = storage.name_key_state().table;
    // SAFETY: `publish_key_table` stored the address of a table reference
    // `storage` retains, to a table it retains, for as long as it lives.
    (address != 0).then(|| unsafe { *(address as *const &dyn KeyTable) })
}

/// Keep one table's resolved member rows for the link and publish each
/// member's under its global metadata's address: `members` holds
/// (metadata address, first row, row count). Replaces anything published
/// before; returns the retained rows.
pub fn publish_rows<'link, 'table>(
    storage: &'link LinkStorage,
    key_bound: usize,
    rows: Vec<Option<EntryRef<'table>>>,
    members: &[(usize, usize, usize)],
) -> &'link [Option<EntryRef<'table>>] {
    let rows = std::mem::ManuallyDrop::new(rows);
    // SAFETY: the allocation came from a Vec of one-word values with
    // usize's size and alignment; each is a nonzero handle or zero (None).
    let words = unsafe { Vec::from_raw_parts(rows.as_ptr().cast_mut().cast::<usize>(), rows.len(), rows.capacity()) };
    let words = storage.retain(words).as_slice();
    let mut keys = storage.name_key_state();
    keys.members.clear();
    keys.key_bound = key_bound;
    keys.members.reserve(members.len());
    for &(metadata, start, count) in members.iter().filter(|member| member.2 != 0) {
        keys.members.insert(metadata, (words[start..start + count].as_ptr() as usize, count));
    }
    // SAFETY: the words are the rows' handles, unchanged.
    unsafe { &*(std::ptr::from_ref(words) as *const [Option<EntryRef<'table>>]) }
}

/// Each `(metadata address, row count)`'s published key words (each row's
/// key is its word shifted right by two, zero for none), and the key bound
/// they share; None when nothing is published. A member whose metadata is
/// not the published slice (or not of that length) gets None.
pub fn rows(
    storage: &LinkStorage,
    metadata: impl Iterator<Item = (usize, usize)>,
) -> Option<(usize, Vec<Option<&[usize]>>)> {
    let keys = storage.name_key_state();
    if keys.members.is_empty() {
        return None;
    }
    let rows = metadata
        .map(|(address, count)| {
            keys.members.get(&address).filter(|&&(_, len)| len == count).map(|&(rows, len)| {
                // SAFETY: `publish_rows` retained the rows in this storage.
                unsafe { std::slice::from_raw_parts(rows as *const usize, len) }
            })
        })
        .collect();
    Some((keys.key_bound, rows))
}
