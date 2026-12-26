use bald_archive_extract::Frontier;
use bald_pe_extract_queue::{Stage, Walk, outcome_differs, walk, walk_with_optional};
use bald_pe_extract_steps::{Parsed, Step};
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
        late_exports: &Default::default(),
    };
    let index = |_| -> Option<&LibraryIndex> { Some(&library) };
    let name = |_, at: usize| archive.index[at].0;
    let load = |_, &reason: &usize, _: &Frontier<'_>| Ok(parsed(vec![reason], vec![]));
    bald_test_support_par::par(|par| walk(par, plan, (index, name), load)).unwrap().order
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

#[test]
fn resume_keeps_pending_fetches_ahead_of_a_new_default_library() {
    let first = archive(vec![(b"a", 10), (b"b", 20)], vec![0, 1], false);
    let extra = archive(vec![(b"c", 30)], vec![2], false);
    let libraries = [library_index(&first, 0, false, |_| None), library_index(&extra, 1, false, |_| None)];
    let object = parsed(vec![], vec![0, 1]);
    let member = |unloaded| {
        Arc::new(Parsed {
            symbols: Arc::new(ArchiveSymbols { defined: vec![0], undefined: vec![2], ..Default::default() }),
            libraries: if unloaded { vec![] } else { vec![1] },
            requests_unloaded: unloaded,
            ..Default::default()
        })
    };
    let run = |symbol_count, resume| {
        let plan = Walk {
            symbol_count,
            defined: vec![],
            command_line: vec![Step::Object(&object), Step::Library(0)],
            deferred_libraries: &[],
            stage_two: &[],
            fallbacks: false,
            banned: &Default::default(),
            late_exports: &Default::default(),
        };
        let mut loads = Vec::new();
        let lookups = (|slot: usize| libraries.get(slot), |_, _| b"".as_slice());
        let load = |at, &id: &usize, _: &Frontier<'_>| {
            loads.push(at);
            Ok(if id == 0 { member(symbol_count == 2) } else { parsed(vec![id], vec![]) })
        };
        let walk = |par: &bald_par::Par| walk_with_optional(par, plan, &[], lookups, load, resume, None);
        let result = bald_test_support_par::par(walk).unwrap();
        (result, loads)
    };
    let ((_, checkpoint), _) = run(2, None);
    let ((resumed, _), loads) = run(3, Some((checkpoint.unwrap(), member(false))));
    let ((fresh, _), _) = run(3, None);
    assert_eq!(loads, [(0, 20), (1, 30)]);
    assert_eq!(resumed.order, [(0, 10), (0, 20), (1, 30)]);
    assert_eq!(outcome_differs(&fresh, &resumed), Vec::<&str>::new());
}

#[test]
fn a_later_pass_continues_after_the_first_stage() {
    // The command line's object needs name 0, whose member needs name 1. The
    // late roots name 2 and, in the second pass, 3, whose member needs 4.
    let library = LibraryIndex { entries: (0..5).map(|id| (id, (1, id as u64))).collect(), ..Default::default() };
    let needs = |id: usize| parsed(vec![id], if id == 0 || id == 3 { vec![id + 1] } else { vec![] });
    let object = needs(5);
    let object = Arc::new(Parsed { alternates: vec![(Arc::from(&b"z"[..]), 6, 4)], ..(*object).clone() });
    let command = parsed(vec![], vec![0, 6]);
    let run = |late: &[usize], stage: Option<&mut Option<Stage>>| {
        let plan = Walk {
            symbol_count: 7,
            defined: vec![],
            command_line: vec![Step::Object(&command), Step::Object(&object), Step::Library(1)],
            deferred_libraries: &[],
            stage_two: late,
            fallbacks: true,
            banned: &Default::default(),
            late_exports: &Default::default(),
        };
        let mut loads = Vec::new();
        let load = |(_, member): (usize, u64), _: &usize, _: &Frontier<'_>| {
            loads.push(member);
            Ok(needs(member as usize))
        };
        let lookups = (|_: usize| Some(&library), |_, _| b"".as_slice());
        let walk = |par: &bald_par::Par| walk_with_optional(par, plan, &[], lookups, load, None, stage);
        let (outcome, _) = bald_test_support_par::par(walk).unwrap();
        (outcome, loads)
    };
    let mut stage = None;
    let (_, first) = run(&[2], Some(&mut stage));
    assert_eq!(first, [0, 1, 2, 4]);
    let (continued, loads) = run(&[2, 3], Some(&mut stage));
    let (fresh, walked) = run(&[2, 3], None);
    assert_eq!(bald_pe_extract_queue::outcome_differs(&continued, &fresh), Vec::<&str>::new());
    // Only what follows the first stage loads again.
    assert_eq!(walked, [&[0, 1][..], &loads].concat());
    assert_eq!(loads, [2, 3, 4]);
}
