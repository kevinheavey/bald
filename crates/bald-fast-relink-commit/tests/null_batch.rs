use bald_env::CacheMode;
use bald_fast_relink_commit::commit_null;
use bald_fast_relink_plan::{CacheMtimeRepair, CacheRenamePlan, NullUpdatePlan};
use bald_input_cache_format::{CacheHeader, load, seal_notes};
use bald_input_cache_notes::{CacheNoteRecord, DecodedCacheNotes, cache_notes_encoded_len, encode_cache_notes};
use bald_input_cache_state::{CacheHandles, open_for_output};
use bald_input_name::NoteTime;
use bald_input_storage::LinkStorage;

const NONE: std::iter::Empty<&str> = std::iter::empty();

/// A null link after `count` inputs were renamed and got new times: the
/// cache holds all of them, sealed, whichever way so many are written.
fn check(count: u64) {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("out");
    let cache = dir.path().join("cache");
    std::fs::write(&output, b"linked bytes").unwrap();
    let storage = LinkStorage::new();
    let names: Vec<_> = (0..count).map(|i| format!("old-{i:03}.o")).collect();
    let offset = CacheHeader::data_offset(0).unwrap();
    let len = cache_notes_encoded_len(names.iter(), NONE, NONE).unwrap();
    let mut bytes = vec![0; offset + len];
    CacheHeader {
        elf_state: None,
        code_root: bald_input_cache_format::CodeRoot::state_map([0; 16]),
        generation: bald_input_cache_format::Generation([0x29; 16]),
        entry_count: 0,
        args_hash: 1,
        rename_args_hash: 1,
        strict_churn: Default::default(),
        output: bald_output_stat::stat_output(&output).unwrap().cache_identity(),
        notes_offset: offset,
        notes_len: len,
        build_id_offset: 0,
        build_id_len: 0,
        build_id_kind: 0,
        incremental: false,
        recent_relink: false,
        size_relocations: false,
    }
    .encode_into(storage.name_hash().keys(), &mut bytes);
    let time = NoteTime { mtime_ns: 10, stamp: 20 };
    let records = names.iter().map(|path| CacheNoteRecord { path, size: 3, time, content_hash: 30 });
    encode_cache_notes(records, NONE, NONE, &mut bytes[offset..]).unwrap();
    seal_notes(&mut bytes).unwrap();
    std::fs::write(&cache, &bytes).unwrap();

    let mut decoded = DecodedCacheNotes::decode(&bytes[offset..], offset).unwrap();
    let (mut repairs, mut writes) = (Vec::new(), Vec::new());
    for i in 0..count {
        let note = decoded.cursor.next_note().unwrap();
        repairs.push(CacheMtimeRepair {
            path: note.path.to_owned(),
            note_mtime_off: note.mtime_field_offset,
            entry_mtime_off: None,
            verified_time: Some(NoteTime { mtime_ns: 40 + i, stamp: 50 + i as u32 }),
        });
        writes.push((note.path_field_offset, format!("new-{i:03}.o")));
    }
    let rename =
        CacheRenamePlan { key_checks: Vec::new(), writes, renamed: Vec::new(), args_hash: 2, rename_args_hash: 1 };
    let session = open_for_output(&storage, &CacheMode::Path(cache.clone()), &output, 1, 1, 0, false).unwrap();
    let handles = CacheHandles::new(Some(&session));
    assert!(handles.commit().read().loaded().is_some());
    let plan = NullUpdatePlan::new(repairs, Some(rename), false, Vec::new());
    bald_test_support_par::par(|par| commit_null(par, handles.commit(), &plan)).unwrap();

    let next = LinkStorage::new();
    let loaded = load(&next, &cache).unwrap();
    let now = bald_output_stat::stat_output(&output).unwrap();
    assert_eq!((loaded.output().identity(), loaded.out_ctime_ns), (now.identity, now.change_ns), "{count}");
    let mut notes = DecodedCacheNotes::decode(loaded.notes, loaded.notes_off).unwrap();
    for i in 0..count {
        let note = notes.cursor.next_note().unwrap();
        assert_eq!((note.path, note.mtime_ns, note.stamp), (&*format!("new-{i:03}.o"), 40 + i, 50 + i as u32));
        assert_eq!((note.size, note.content_hash), (3, 30));
    }
    // The command hashes are the new link's.
    let reopened = open_for_output(&next, &CacheMode::Path(cache), &output, 2, 1, 0, false).unwrap();
    assert!(CacheHandles::new(Some(&reopened)).commit().read().loaded().is_some());
}

#[test]
fn null_links_record_few_and_many_changed_inputs() {
    for count in [1, 31, 32, 200] {
        check(count);
    }
}
