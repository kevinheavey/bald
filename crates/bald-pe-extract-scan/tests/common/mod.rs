use bald_pe_extract_types::CachedArchive;

/// A regular archive with only its name index materialized.
pub(crate) fn archive(index: Vec<(&[u8], u64)>, ids: Vec<usize>) -> CachedArchive<'_> {
    CachedArchive {
        index: index.into(),
        index_ids: ids.into(),
        members: Default::default(),
        lazy_object: false,
        sorted_index: Default::default(),
    }
}
