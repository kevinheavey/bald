use bald_archive_providers::Symbols;
use bald_pe_extract_scan::{events::Reads, providers::Providers};
use bald_pe_extract_types::{ArchiveSymbols, names::ArchiveNames};
use std::{path::PathBuf, sync::Arc};

/// An empty AMD64 object: a file header and nothing else.
fn object(rank: u32, load_order: u32) -> bald_pe_extract_types::ParsedCoff<'static> {
    static HEADER: [u8; 20] = [0x64, 0x86, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut object = bald_coff::CoffObject::parse("member.o", &HEADER).unwrap();
    object.origin = object.origin.with_rank(rank).with_load_order(load_order, true);
    Arc::new(object)
}

/// A restart replays the members earlier passes loaded after the command
/// line's objects; `slots` lists only the latter, and each member's rank
/// names its archive.
#[test]
fn a_restart_times_an_earlier_pass_member_at_its_archive() {
    let paths: Vec<PathBuf> = ["use.o", "other.o", "lib.a"].into_iter().map(Into::into).collect();
    let mut names = ArchiveNames::default();
    let value = names.intern(b"value");
    let summaries = [
        Arc::new(ArchiveSymbols { undefined: vec![value], ..Default::default() }),
        Arc::new(ArchiveSymbols::default()),
        Arc::new(ArchiveSymbols { defined: vec![value], ..Default::default() }),
    ];
    let slots = [0, 1];
    let index = [Some((2, 10))];
    let archives = [(
        2,
        bald_pe_extract_types::CachedArchive {
            index: vec![(b"value".as_slice(), 10)].into(),
            index_ids: vec![value].into(),
            members: Default::default(),
            lazy_object: false,
            sorted_index: Default::default(),
        },
    )]
    .into_iter()
    .collect();
    let candidates = Arc::new(Providers::candidates(&archives, &index));
    let providers = Providers::new(&paths, &Default::default(), candidates, &names, &summaries[..2], &slots).unwrap();
    // The member arrived in an earlier pass, at its archive's event.
    let arrival = providers.loaded(providers.event(2));
    let objects = [object(0, 0), object(1, 0), object(2, arrival)];
    let reads = Reads::new(&providers, &summaries, (&slots, &objects, &slots, 2), &Symbols::default(), &[], &[]);
    let member = providers.key(2, arrival).0;
    assert!(reads.definitions.contains(&(member, value)), "{:?}", reads.definitions);
}
