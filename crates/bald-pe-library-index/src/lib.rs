//! lld-link mode's per-library symbol tables, built before its queue walk:
//! each library's names with their members, as `bald-pe-extract-scan`'s
//! walk reads them.
use bald_pe_extract_types::names::ArchiveNames;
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
    /// In an ARM64EC link, each entry's function's other spelling's name ID
    /// (`usize::MAX` for none), and whether the entry is the ARM64EC
    /// spelling, which [`ec_pairs`] adds; otherwise empty.
    pub pairs: Vec<(usize, bool)>,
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
    let by_name = archive.sorted_index.by_name();
    let mut library = LibraryIndex {
        entries: Vec::with_capacity(index.len()),
        positions: Vec::with_capacity(if by_name { index.len() } else { 0 }),
        pairs: Vec::new(),
    };
    for (at, _, id, offset) in entries(archive, i386, lookup) {
        library.entries.push((id, (slot, offset)));
        if by_name {
            library.positions.push(at);
        }
    }
    library
}

/// [`LibraryIndex::pairs`] of `archive`'s index: the ID of each entry's other
/// ARM64EC spelling (`bald_pe_arm64ec_names::pair`), a new one if no input
/// read so far names it, as a member loaded later can refer to it.
pub fn ec_pairs<'a>(
    archive: &bald_pe_extract_types::CachedArchive<'a>,
    i386: bool,
    names: &mut ArchiveNames<'a>,
) -> Vec<(usize, bool)> {
    let listed: Vec<&[u8]> = entries(archive, i386, |name| names.lookup(name)).map(|(_, name, ..)| name).collect();
    (listed.into_iter())
        .map(|name| {
            let pair = (!name.starts_with(b"__imp_")).then(|| bald_pe_arm64ec_names::pair(name)).flatten();
            (pair.map_or(usize::MAX, |pair| names.intern_owned(pair)), bald_pe_arm64ec_names::is_mangled(name))
        })
        .collect()
}

/// `archive`'s index entries a library index keeps: each one's position,
/// name, name ID and member.
fn entries<'s, 'a>(
    archive: &'s bald_pe_extract_types::CachedArchive<'a>,
    i386: bool,
    lookup: impl Fn(&[u8]) -> Option<usize> + 's,
) -> impl Iterator<Item = (usize, &'a [u8], usize, u64)> + 's {
    let index = &archive.index;
    let ids = (archive.index_ids.len() == index.len()).then_some(&archive.index_ids[..]);
    (index.iter().enumerate())
        .filter(move |&(_, &(name, offset))| !imported_dll_main(archive, name, offset, i386))
        .filter_map(move |(at, &(name, offset))| {
            Some((at, name, ids.map_or_else(|| lookup(name), |ids| Some(ids[at]))?, offset))
        })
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

/// [`index_libraries`] for an ARM64EC link, whose libraries' indexes also
/// carry their entries' [`LibraryIndex::pairs`].
pub fn index_ec_libraries<'a>(
    par: &bald_par::Par,
    archives: &rustc_hash::FxHashMap<usize, bald_pe_extract_types::CachedArchive<'a>>,
    indexes: &mut rustc_hash::FxHashMap<usize, LibraryIndex>,
    names: &mut ArchiveNames<'a>,
) {
    let known = &*names;
    index_libraries(par, archives, indexes, false, |name| known.lookup(name));
    let mut new: Vec<_> =
        indexes.iter_mut().filter(|(_, library)| library.pairs.len() != library.entries.len()).collect();
    new.sort_unstable_by_key(|(slot, _)| **slot);
    for (slot, library) in new {
        library.pairs = ec_pairs(&archives[slot], false, names);
    }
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
    // Nearly every name has another length, or ends otherwise: neither its
    // bytes nor its prefixes are read.
    if !(b"DllMain".len()..=b"__imp__DllMain".len()).contains(&name.len()) || !name.ends_with(b"DllMain") {
        return false;
    }
    let name = name.strip_prefix(b"__imp_").unwrap_or(name);
    let name = if i386 { name.strip_prefix(b"_") } else { Some(name) };
    name == Some(b"DllMain") && matches!(archive.member(offset), Some(bald_coff_archive::Member::Import(_)))
}
