//! The archive-name table and the keys its final selection resolved each
//! lazy member's global rows to, handed from extraction to resolution
//! through link storage. Resolution then numbers names by key, and takes a
//! member global's key instead of hashing its name again.
use bald_input_storage::LinkStorage;
use bald_resolve_lazy_table::{EntryRef, LazyTable};

// EntryRef wraps a NonZeroUsize transparently. None is the zero word.
const _: [(); std::mem::size_of::<usize>()] = [(); std::mem::size_of::<Option<EntryRef<'_>>>()];
const _: [(); std::mem::align_of::<usize>()] = [(); std::mem::align_of::<Option<EntryRef<'_>>>()];

/// Publish the final selection's table, which `storage` retains, in place
/// of anything published before.
pub fn publish_table(storage: &LinkStorage, table: LazyTable) -> &LazyTable {
    let table = storage.retain(table);
    let address = std::ptr::from_ref(table) as usize;
    storage.with_name_keys(|keys| {
        keys.members.clear();
        keys.key_bound = 0;
        keys.table = address;
    });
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
    let address = storage.with_name_keys(|keys| keys.table);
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
    let rows = storage.retain_copy_slice(rows);
    storage.with_name_keys(|keys| {
        keys.members.clear();
        keys.key_bound = key_bound;
        keys.members.reserve(members.len());
        for &(metadata, start, count) in members.iter().filter(|member| member.2 != 0) {
            keys.members.insert(metadata, (rows[start..start + count].as_ptr() as usize, count));
        }
    });
    rows
}

/// Permit at most one missing row per eight occurrences. Compare
/// against the quotient so even a full-width count cannot wrap.
#[inline]
pub fn use_partition(enabled: bool, occurrences: usize, rowed: usize) -> bool {
    enabled && occurrences.saturating_sub(rowed) <= occurrences / 8
}

/// A shard owns whole ranges. The last boundary is the exclusive end.
#[inline]
pub fn valid_partition(ranges: &[usize], shards: usize) -> bool {
    ranges.len() > shards && (ranges.len() - 1).is_power_of_two()
}

fn matching(found: Option<(usize, usize)>, count: usize) -> Option<(usize, usize)> {
    match found {
        Some((rows, len)) if len == count => Some((rows, len)),
        _ => None,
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
    let metadata: Vec<(usize, usize)> = metadata.collect();
    let (key_bound, found) = storage.with_name_keys(|keys| {
        if keys.members.is_empty() {
            return None;
        }
        let found: Vec<Option<(usize, usize)>> =
            metadata.iter().map(|&(address, count)| matching(keys.members.get(&address).copied(), count)).collect();
        Some((keys.key_bound, found))
    })?;
    let rows = found
        .into_iter()
        .map(|row| {
            row.map(|(rows, len)| {
                // SAFETY: publish_rows retained these immutable rows in this storage.
                // Each Option<EntryRef> has usize's layout, including the zero niche.
                unsafe { std::slice::from_raw_parts(rows as *const usize, len) }
            })
        })
        .collect();
    Some((key_bound, rows))
}

#[cfg(test)]
mod tests {
    use super::{matching, use_partition, valid_partition};

    #[test]
    fn reuse_requires_the_published_length() {
        assert_eq!(matching(None, 2), None);
        assert_eq!(matching(Some((4, 3)), 2), None);
        assert_eq!(matching(Some((4, 2)), 2), Some((4, 2)));
    }

    #[test]
    fn one_eighth_of_the_rows_may_miss() {
        for n in 0..=128 {
            for kept in 0..=129 {
                assert_eq!(use_partition(true, n, kept), (n - n.min(kept)) * 8 <= n);
                assert!(!use_partition(false, n, kept));
            }
        }
        let n = usize::MAX;
        assert!(!use_partition(true, n, 0));
        assert!(use_partition(true, n, n - n / 8));
        assert!(!use_partition(true, n, n - n / 8 - 1));
    }

    #[test]
    fn partition_needs_the_final_boundary_and_complete_shards() {
        for count in 0..=34 {
            assert_eq!(valid_partition(&[0; 34][..count], 16), count == 17 || count == 33);
        }
    }
}
