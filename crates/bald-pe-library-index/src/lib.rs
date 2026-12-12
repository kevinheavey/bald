//! lld-link mode's per-library symbol tables, built before its queue walk:
//! each library's names with their members, as `bald-pe-extract-scan`'s
//! walk reads them.
use rayon::prelude::*;
type Member = (usize, u64);

/// A library's names in its first linker member's order, each with its
/// member. lld-link walks a library with a sorted second linker member by
/// name instead; only the fetches a read queues need that order, so the
/// walk sorts those, not every name (sorting Chromium-sized libraries whole
/// cost most of the extraction phase).
#[derive(Clone, Default)]
pub struct LibraryIndex {
    pub entries: Vec<(usize, Member)>,
    /// For a library walked by name, each entry's place in the archive's
    /// `index`, which holds its name; otherwise empty.
    pub positions: Vec<usize>,
}

/// `archive`'s names, each with its member at input `slot`. `lookup` names
/// an entry only when the archive carries no interned IDs for its index.
pub fn library_index(
    archive: &bald_pe_extract_types::CachedArchive<'_>,
    slot: usize,
    i386: bool,
    lookup: impl Fn(&[u8]) -> Option<usize>,
) -> LibraryIndex {
    let index = &archive.index;
    let ids = (archive.index_ids.len() == index.len()).then_some(&archive.index_ids[..]);
    let by_name = archive.sorted_index.by_name();
    let mut library = LibraryIndex {
        entries: Vec::with_capacity(index.len()),
        positions: Vec::with_capacity(if by_name { index.len() } else { 0 }),
    };
    for (at, &(name, offset)) in index.iter().enumerate() {
        if imported_dll_main(archive, name, offset, i386) {
            continue;
        }
        let Some(id) = ids.map_or_else(|| lookup(name), |ids| Some(ids[at])) else {
            continue;
        };
        library.entries.push((id, (slot, offset)));
        if by_name {
            library.positions.push(at);
        }
    }
    library
}

/// Index, in parallel, every library in `archives` not yet in `indexes`.
pub fn index_libraries(
    par: &bald_par::Par,
    archives: &rustc_hash::FxHashMap<usize, bald_pe_extract_types::CachedArchive<'_>>,
    indexes: &mut rustc_hash::FxHashMap<usize, LibraryIndex>,
    i386: bool,
    lookup: impl Fn(&[u8]) -> Option<usize> + Sync,
) {
    let missing: Vec<usize> = archives.keys().copied().filter(|slot| !indexes.contains_key(slot)).collect();
    let built: Vec<_> =
        par.into_iter(missing).map(|slot| (slot, library_index(&archives[&slot], slot, i386, &lookup))).collect();
    indexes.extend(built);
}

/// Whether `name` at `offset` is `DllMain` (or its `__imp_` spelling) that an
/// import library provides. lld-link skips those, so a program's own
/// `DllMain` is never another DLL's: Xinput.lib exports one, and binding to it
/// crashed XInput1_4.dll on load (LLD #82050, #146610).
pub fn imported_dll_main(
    archive: &bald_pe_extract_types::CachedArchive<'_>,
    name: &[u8],
    offset: u64,
    i386: bool,
) -> bool {
    // Nearly every name ends otherwise; skip its prefixes unread.
    if !name.ends_with(b"DllMain") {
        return false;
    }
    let name = name.strip_prefix(b"__imp_").unwrap_or(name);
    let name = if i386 { name.strip_prefix(b"_") } else { Some(name) };
    name == Some(b"DllMain") && matches!(archive.member(offset), Some(bald_coff_archive::Member::Import(_)))
}
