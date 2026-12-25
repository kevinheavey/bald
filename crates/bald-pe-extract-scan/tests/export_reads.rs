use bald_archive_extract::IdState;
use bald_archive_providers::Symbols;
use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_scan::{events::Reads, providers::Providers, walk};
use bald_pe_extract_types::ArchiveSymbols;
use std::{path::PathBuf, sync::Arc};

fn selected(def_slot: usize) -> Vec<u64> {
    let paths: Vec<PathBuf> = ["early.def", "provider.a", "local.o", "late.def"].into_iter().map(Into::into).collect();
    let mut names = ArchiveNames::default();
    let id = names.intern(b"helper");
    let summaries = [Arc::new(ArchiveSymbols { defined: vec![id], ..Default::default() })];
    let slots = [2];
    let index = [Some((1, 10))];
    let providers =
        Providers::new(&paths, &Default::default(), Default::default(), &names, &summaries, &slots).unwrap();
    providers.reference_at(id, providers.event(def_slot));
    let reads = Reads::new(
        &providers,
        &summaries,
        (&slots, &[], &bald_pe_extract_types::DefinitionSlots::derive(&slots, paths.len(), |_| false).unwrap(), 1),
        &Symbols::default(),
        &[],
        &[],
        &[(providers.event(def_slot), id, false)],
    )
    .unwrap();
    let mut selected = Vec::new();
    walk::extend(
        IdState::new(1).unwrap(),
        reads,
        |id| providers.resolve(id, &index),
        |(_, offset), _, _| {
            selected.push(offset);
            Ok(Symbols { defined: vec![id], undefined: vec![] })
        },
        |member, id| providers.arrival(id, member.0),
    )
    .unwrap();
    selected
}

#[test]
fn early_def_export_loads_before_a_later_local_definition() {
    assert_eq!(selected(0), [10]);
}

#[test]
fn late_def_export_binds_the_definition_already_read() {
    assert!(selected(3).is_empty());
}
