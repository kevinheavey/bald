use bald_pe_extract_queue::{Parsed, Step, Walk, walk};
use bald_pe_extract_types::{ArchiveSymbols, CachedArchive};
use bald_pe_library_index::{LibraryIndex, library_index};
use std::sync::Arc;

fn archive(index: Vec<(&'static [u8], u64)>, index_ids: Vec<usize>, sorted_index: bool) -> CachedArchive<'static> {
    CachedArchive {
        index: index.into(),
        index_ids: index_ids.into(),
        members: Default::default(),
        lazy_object: false,
        sorted_index: if sorted_index {
            bald_coff_archive::Traversal::NameOrder
        } else {
            bald_coff_archive::Traversal::MemberOrder
        },
    }
}

fn parsed(defined: Vec<usize>, undefined: Vec<usize>) -> Arc<Parsed> {
    let symbols = Arc::new(ArchiveSymbols { defined, undefined, ..Default::default() });
    Arc::new(Parsed { symbols, ..Default::default() })
}

/// The members an object referencing every name loads from `archive`, a
/// library after it on the command line at `slot`, in load order.
fn loads_at(archive: &CachedArchive<'static>, slot: usize, names: usize) -> Vec<(usize, u64)> {
    let library = library_index(archive, slot, false, |_| None);
    let object = parsed(vec![], (0..names).collect());
    let command_line = vec![Step::Object(&object), Step::Library(slot)];
    let plan = Walk {
        symbol_count: names,
        defined: vec![],
        command_line,
        deferred_libraries: &[],
        stage_two: &[],
        fallbacks: false,
        banned: &Default::default(),
    };
    let index = |_| -> Option<&LibraryIndex> { Some(&library) };
    let name = |_, at: usize| archive.index[at].0;
    walk(plan, (index, name), |_, &reason: &usize, _: &_| Ok(parsed(vec![reason], vec![]))).unwrap().order
}

fn loads(archive: &CachedArchive<'static>, names: usize) -> Vec<u64> {
    loads_at(archive, 1, names).into_iter().map(|(_, offset)| offset).collect()
}

#[test]
fn a_sorted_library_fetches_in_name_order() {
    // Shared 8-byte prefixes, prefixes of one another and a repeated name,
    // whose first entry in the first linker member's order provides it.
    let names: [&[u8]; 7] = [b"f_12_345_9", b"abcdefgh1", b"a", b"f_12_345_10", b"abcdefgh", b"a\0", b"a"];
    let ids = [0, 1, 2, 3, 4, 5, 2];
    let index: Vec<(&[u8], u64)> = names.iter().enumerate().map(|(at, &name)| (name, 10 * at as u64)).collect();
    let sorted = archive(index.clone(), ids.to_vec(), true);
    assert_eq!(loads(&sorted, 6), [20, 50, 40, 10, 30, 0]);
    let unsorted = archive(index, ids.to_vec(), false);
    assert_eq!(loads(&unsorted, 6), [0, 10, 20, 30, 40, 50]);
}

#[test]
fn names_without_interned_ids_are_looked_up() {
    let archive = archive(vec![(b"b".as_slice(), 1), (b"a", 2), (b"c", 3)], vec![], true);
    let lookup = |name: &[u8]| (name != b"c").then(|| usize::from(name[0]));
    let library = library_index(&archive, 4, false, lookup);
    assert_eq!(library.entries, [(usize::from(b'b'), (4, 1)), (usize::from(b'a'), (4, 2))]);
    assert_eq!(library.positions, [0, 1]);
}

#[test]
fn members_too_large_to_pack_still_load() {
    let far = 1 << 44;
    let archive = archive(vec![(b"b".as_slice(), far), (b"a", 3)], vec![1, 0], true);
    let slot = 1 << 20;
    assert_eq!(loads_at(&archive, slot, 2), [(slot, 3), (slot, far)]);
    assert_eq!(loads_at(&archive, 1, 2), [(1, 3), (1, far)]);
}
