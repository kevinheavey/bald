mod common;

use bald_archive_providers::Symbols;
use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_scan::{
    events::Reads,
    providers::{LoadOrder, Providers},
};
use bald_pe_extract_types::ArchiveSymbols;
use std::{path::PathBuf, sync::Arc};

/// An empty AMD64 object: a file header and nothing else.
fn object(rank: u32, load_order: u32) -> bald_pe_extract_types::ParsedCoff<'static> {
    static HEADER: [u8; 20] = [0x64, 0x86, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut object = bald_coff::CoffObject::parse("member.o", &HEADER).unwrap();
    object.origin = object.origin.with_rank(rank).try_with_load_order(load_order as usize, true).unwrap();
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
    let archives = [(2, common::archive(vec![(b"value", 10)], vec![value]))].into_iter().collect();
    let candidates = Arc::new(Providers::candidates(&archives, &index));
    let providers = Providers::new(&paths, &Default::default(), candidates, &names, &summaries[..2], &slots).unwrap();
    // The member arrived in an earlier pass, at its archive's event.
    let arrival = providers.loaded(providers.event(2)).unwrap();
    let objects = [object(0, 0), object(1, 0), object(2, arrival.get())];
    let reads = Reads::new(
        &providers,
        &summaries,
        (&slots, &objects, &bald_pe_extract_types::DefinitionSlots::derive(&slots, paths.len(), |_| false).unwrap(), 2),
        &Symbols::default(),
        &[],
        &[],
        &[],
    )
    .unwrap();
    let member = providers.load_event(2, Some(arrival)).unwrap();
    assert!(reads.definitions.contains(&(member, value)), "{:?}", reads.definitions);
}

#[test]
fn restored_orders_use_the_current_directory_and_reject_missing_events() {
    let paths = ["a.a", "b.a", "a.a"].map(PathBuf::from);
    let mut providers =
        Providers::new(&paths, &Default::default(), Default::default(), &ArchiveNames::default(), &[], &[]).unwrap();
    let mut restored = vec![2 << 32, 0];
    providers.restore_events(&mut restored);
    let mut objects = [object(2, 1), object(0, 0), object(2, 2)];
    let loads = providers.loads();
    loads.order(&mut objects).unwrap();
    assert_eq!(objects.each_ref().map(|object| object.origin.load_order()), [0, 2, 1]);
    assert_eq!(loads.insertion(&objects, &object(1, 0)), Some(2));
    assert!(loads.order(&mut [object(1, 3)]).is_err());
    assert!(loads.order(&mut [object(0, 0), object(1, 3), object(1, 0)]).is_err());
    assert!(loads.insertion(&[object(2, 3)], &object(1, 0)).is_none());
    assert!(providers.load_event(1, LoadOrder::from_raw(3)).is_err());
}
