use bald_cache_metadata_types::CacheInvariantError;
use bald_cache_metadata_types::{BuildIdKind, BuildIdRecord, OutputMetadataKind};
use bald_env::CacheMode;
use bald_input_cache_state::{
    CacheHandles, finish_recording, note_miss, note_warning, open_for_output, record_build_id, validate_recording,
};
use bald_input_storage::LinkStorage;
use std::path::Path;

#[test]
fn warning_producers_share_order_and_preserve_repeated_messages() {
    let dir = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let session = open_for_output(
        &storage,
        &CacheMode::Path(dir.path().join("cache")),
        &dir.path().join("output"),
        1,
        1,
        0,
        false,
    )
    .unwrap();
    let handles = CacheHandles::new(Some(&session));
    note_warning(handles.recorder(), "first");
    note_miss(handles.recorder(), Path::new("absent-library"));
    note_warning(handles.recorder(), "second");
    note_warning(handles.recorder(), "first");
    let (_, pending) = finish_recording(handles.commit(), Vec::new()).unwrap().into_parts();
    let mut misses = pending.misses;
    misses.sort_unstable();
    misses.dedup();
    let warnings: Vec<_> = misses.iter().filter_map(|path| bald_input_cache_notes::replayed_warning(path)).collect();
    assert_eq!(warnings, ["first", "second", "first"]);
}

#[test]
fn worker_invariant_is_reported_at_the_join_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let session = open_for_output(
        &storage,
        &CacheMode::Path(dir.path().join("cache")),
        &dir.path().join("output"),
        1,
        1,
        0,
        false,
    )
    .unwrap();
    let handles = CacheHandles::new(Some(&session));
    record_build_id(handles.recorder(), BuildIdRecord::new(0x120, 20, BuildIdKind::Hash));
    record_build_id(handles.recorder(), BuildIdRecord::new(0x220, 16, BuildIdKind::Hex));
    assert_eq!(
        validate_recording(handles.commit()),
        Err(CacheInvariantError::DuplicateOutputMetadata(OutputMetadataKind::BuildId))
    );
}

fn sample(path: &str) -> bald_input_cache_records::Record<'_> {
    use bald_input_cache_records::Record;
    Record {
        path,
        size: 12,
        mtime_ns: 9,
        stamp: 7,
        nsyms: 0,
        first_global: 0,
        strtab_len: 0,
        symtab_hash: 0,
        meta: &[],
        sig: &[],
        seclens: &[],
        gcpre: None,
        mergescan: Vec::new(),
        data: b"actual bytes",
        jobs: Vec::new(),
        opaque: Box::new([]),
        deletions: Vec::new(),
        sym_slots: Vec::new(),
        fde_slots: Vec::new(),
        dynsym_slots: Vec::new(),
    }
}

#[test]
fn only_keyed_records_keep_scans_and_members_still_record_misses_and_placements() {
    use bald_cache_gc_codec::GcPreParts;
    use bald_input_cache_format::MergeScanSec;
    use bald_input_cache_state::{
        append_record_merge_scans, push_members, push_record, push_records, record_jobs, set_record_gcpre,
    };
    use bald_input_cache_types::SectionCopyRecord;
    use bald_input_types::{CacheRecordId, SectionId};
    let dir = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let session =
        open_for_output(&storage, &CacheMode::Path(dir.path().join("cache")), &dir.path().join("out"), 1, 1, 0, true)
            .unwrap();
    let handles = CacheHandles::new(Some(&session));
    let recorder = handles.recorder();
    // A key can look like a member name. A --start-lib member need not.
    // All five have the same symtab hash, including the keyed objects.
    let id = CacheRecordId::from_index;
    assert_eq!(push_record(recorder, sample("obj(o)")), id(0));
    assert_eq!(push_members(recorder, vec![sample("a(b)"), sample("loose.o")]), Some(1));
    assert_eq!(push_records(recorder, vec![sample("also.o")]), Some(3));
    assert_eq!(push_members(recorder, vec![sample("second.a(c)")]), Some(4));
    let section = SectionId::from_u32(1);
    let scan = MergeScanSec { shndx: section, offsets: &[0; 8], long: &[], order: &[], frags: &[], hashed2: true };
    let gc = GcPreParts {
        lld: false,
        edges: &[],
        offsets: &[0],
        referenced: &[],
        rank: &[0],
        pinned: &[],
        fdes: &[],
        personalities: &[],
    };
    assert!(!set_record_gcpre(recorder, None, gc));
    assert!(!append_record_merge_scans(recorder, [(None, scan, false)].into_iter()));
    for index in 0..5 {
        assert!(set_record_gcpre(recorder, id(index), gc));
        record_jobs(recorder, id(index), vec![SectionCopyRecord::new(section, index as u64 * 16, 12)], vec![]);
    }
    // Every miss in the batch belongs to a patch-only record.
    assert!(append_record_merge_scans(recorder, (0..5).map(|i| (id(i), scan, matches!(i, 0 | 3)))));
    let (_, pending) = finish_recording(handles.commit(), vec![]).unwrap().into_parts();
    assert_eq!(pending.records.len(), 5);
    for (i, record) in pending.records.iter().enumerate() {
        assert_eq!(record.gcpre.is_some(), matches!(i, 0 | 3));
        assert_eq!(record.mergescan.len(), usize::from(matches!(i, 0 | 3)));
        assert_eq!(record.jobs[0].output_offset, i as u64 * 16);
    }
}

#[test]
fn input_only_capability_keeps_dependencies_and_vetoes_but_no_derived_records() {
    use bald_input_cache_state::{incremental_enabled, note_input, null_allowed, push_record, veto_null};
    use bald_input_name::NoteTime;
    let dir = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let session =
        open_for_output(&storage, &CacheMode::Path(dir.path().join("cache")), &dir.path().join("out"), 1, 1, 0, true)
            .unwrap();
    let handles = CacheHandles::new(Some(&session)).inputs_only();
    let recorder = handles.recorder();
    assert!(!recorder.is_enabled());
    assert!(recorder.captures_inputs());
    assert!(!recorder.read().is_enabled());
    assert!(recorder.read().loaded().is_none());
    assert!(!incremental_enabled(recorder.read()));
    recorder.enable_copy_hash();
    assert!(!recorder.read().input_snapshots_enabled());
    assert!(recorder.copy_hashes().is_none());
    let time = NoteTime { mtime_ns: 9, stamp: 7 };
    note_input::<true>(recorder, "input.o", b"actual bytes", time);
    note_miss(recorder, Path::new("missing.a"));
    note_warning(recorder, "retained warning");
    assert!(null_allowed(recorder.read()));
    veto_null(recorder);
    assert!(!null_allowed(recorder.read()));
    assert!(push_record(recorder, sample("input.o")).is_none());
    let (_, pending) = finish_recording(handles.commit(), vec!["input.o"]).unwrap().into_parts();
    assert!(pending.records.is_empty());
    assert_eq!(pending.notes.len(), 1);
    assert_eq!(pending.notes[0].data, b"actual bytes");
    assert_eq!(pending.notes[0].time, time);
    assert_eq!(pending.misses.len(), 2);
}

#[test]
fn environment_probes_keep_the_reserved_protocol_through_the_recorder() {
    let dir = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let session =
        open_for_output(&storage, &CacheMode::Path(dir.path().join("cache")), &dir.path().join("out"), 1, 1, 0, false)
            .unwrap();
    let handles = CacheHandles::new(Some(&session));
    let probe = bald_input_cache_notes::environment::snapshot(&[bald_env::Var::Path]);
    note_miss(handles.recorder(), Path::new(&probe));
    let (_, data) = finish_recording(handles.commit(), Vec::new()).unwrap().into_parts();
    assert_eq!(data.misses, [probe]);
    assert!(bald_input_cache_notes::environment::is_probe(&data.misses[0]));
    assert_eq!(bald_input_cache_notes::environment::matches_probe(&data.misses[0]), Some(true));
}
