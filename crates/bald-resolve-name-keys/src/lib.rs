//! The archive-name table and the keys its final selection resolved each
//! lazy member's global rows to, handed from extraction to resolution
//! through link storage. Resolution then numbers names by key, and takes a
//! member global's key instead of hashing its name again.
use bald_input_storage::LinkStorage;
use bald_resolve_lazy_table::{EntryRef, LazyTable};

// `Option<EntryRef>` is one nonzero word: published rows are plain words.
const _: [(); std::mem::size_of::<usize>()] = [(); std::mem::size_of::<Option<EntryRef<'_>>>()];

/// Publish the final selection's table, which `storage` retains, in place
/// of anything published before.
pub fn publish_table(storage: &LinkStorage, table: LazyTable) -> &LazyTable {
    let table = storage.retain(table);
    let mut keys = storage.name_key_state();
    keys.members.clear();
    keys.key_bound = 0;
    keys.probe = 0;
    keys.narrow = false;
    keys.table = std::ptr::from_ref(table) as usize;
    table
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
pub fn table(storage: &LinkStorage) -> Option<&LazyTable> {
    let address = storage.name_key_state().table;
    // SAFETY: `publish_table` stored the address of a table `storage`
    // retains for as long as it lives.
    (address != 0).then(|| unsafe { &*(address as *const LazyTable) })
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
    keys.narrow = false;
    keys.key_bound = key_bound;
    keys.members.reserve(members.len());
    for &(metadata, start, count) in members.iter().filter(|member| member.2 != 0) {
        keys.members.insert(metadata, (words[start..start + count].as_ptr() as usize, count));
    }
    // SAFETY: the words are the rows' handles, unchanged.
    unsafe { &*(std::ptr::from_ref(words) as *const [Option<EntryRef<'table>>]) }
}

/// Publish per-row name words from an extraction without a table (each
/// row's word is its name's key shifted left by two, zero for none) under
/// each input's global metadata address: `inputs` holds (metadata address,
/// words). `key_bound` exceeds every key. Resolution's keyed numbering
/// ignores them (no table is published); a resolver that knows their source
/// reads them through `rows`.
pub fn publish_words(
    storage: &LinkStorage,
    probe: Box<dyn bald_resolve_names::KeyProbe + Send>,
    key_bound: usize,
    inputs: Vec<(usize, Vec<u32>)>,
) {
    let inputs = storage.retain(inputs).as_slice();
    let probe = storage.retain(probe);
    let mut keys = storage.name_key_state();
    keys.table = 0;
    keys.probe = std::ptr::from_ref(probe) as usize;
    keys.narrow = true;
    keys.members.clear();
    keys.key_bound = key_bound;
    keys.members.reserve(inputs.len());
    for (metadata, words) in inputs.iter().filter(|input| !input.1.is_empty()) {
        keys.members.insert(*metadata, (words.as_ptr() as usize, words.len()));
    }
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
    if keys.members.is_empty() || keys.narrow {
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

/// Each `(metadata address, row count)`'s 32-bit row words from
/// `publish_words` (a row's key is its word shifted right by two, zero for
/// none), and the key bound; None unless `publish_words` published them. A
/// member whose metadata is not the published slice (or not of that
/// length) gets None.
pub fn rows32(
    storage: &LinkStorage,
    metadata: impl Iterator<Item = (usize, usize)>,
) -> Option<(usize, Vec<Option<&[u32]>>)> {
    let keys = storage.name_key_state();
    if keys.members.is_empty() || !keys.narrow {
        return None;
    }
    let rows = metadata
        .map(|(address, count)| {
            keys.members.get(&address).filter(|&&(_, len)| len == count).map(|&(rows, len)| {
                // SAFETY: `publish_words` retained the rows in this storage.
                unsafe { std::slice::from_raw_parts(rows as *const u32, len) }
            })
        })
        .collect();
    Some((keys.key_bound, rows))
}

/// The probe `publish_words` published with its rows, if any.
pub fn probe(storage: &LinkStorage) -> Option<&dyn bald_resolve_names::KeyProbe> {
    let address = storage.name_key_state().probe;
    // SAFETY: `publish_words` stored the address of a boxed probe that
    // `storage` retains for as long as it lives.
    (address != 0).then(|| -> &dyn bald_resolve_names::KeyProbe {
        unsafe { &**(address as *const Box<dyn bald_resolve_names::KeyProbe + Send>) }
    })
}
