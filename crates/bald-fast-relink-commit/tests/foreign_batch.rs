use bald_env::CacheMode;
use bald_fast_relink_commit::commit_foreign_state;
use bald_fast_relink_plan::{CacheUpdatePlan, ChangedInput, Churn, ForeignChanges};
use bald_input_cache_format::{CacheHeader, load, seal_notes};
use bald_input_cache_io::stat_path;
use bald_input_cache_notes::{CacheNoteRecord, DecodedCacheNotes, cache_notes_encoded_len, encode_cache_notes};
use bald_input_cache_state::{CacheHandles, open_for_output};
use bald_input_name::NoteTime;
use bald_input_storage::LinkStorage;

#[test]
fn foreign_batches_seal_all_fields_before_committing_the_output_identity() {
    let changed_state = Some(std::num::NonZeroU128::MIN);
    for (invalid, state) in [(false, None), (true, None), (false, changed_state), (true, changed_state)] {
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("out");
        let cache = dir.path().join("cache");
        std::fs::write(&output, b"old").unwrap();
        let stat = bald_output_stat::stat_output(&output).unwrap();
        let original = stat.identity;
        let storage = LinkStorage::new();
        let names: Vec<_> = (0..64).map(|i| format!("part-{i}.o")).collect();
        let offset = CacheHeader::data_offset(0).unwrap();
        let len =
            cache_notes_encoded_len(names.iter(), std::iter::empty::<&str>(), std::iter::empty::<&str>()).unwrap();
        let mut bytes = vec![0; offset + len];
        CacheHeader {
            elf_state: None,
            code_root: bald_input_cache_format::CodeRoot::state_map([0; 16]),
            generation: bald_input_cache_format::Generation([0x29; 16]),
            entry_count: 0,
            args_hash: 1,
            rename_args_hash: 1,
            strict_churn: Default::default(),
            output: stat.cache_identity(),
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
        encode_cache_notes(
            names.iter().map(|path| CacheNoteRecord {
                path,
                size: 3,
                time: NoteTime { mtime_ns: 10, stamp: 20 },
                content_hash: 30,
            }),
            std::iter::empty::<&str>(),
            std::iter::empty::<&str>(),
            &mut bytes[offset..],
        )
        .unwrap();
        seal_notes(&mut bytes).unwrap();
        let mut decoded = DecodedCacheNotes::decode(&bytes[offset..], offset).unwrap();
        let files = names
            .iter()
            .enumerate()
            .map(|(i, path)| {
                let mut note = decoded.cursor.next_note().unwrap();
                if invalid && i == 63 {
                    // Valid geometry at an invalid file location exercises
                    // the mapped write bounds independently of construction.
                    note.size_field_offset += bytes.len();
                    note.mtime_field_offset += bytes.len();
                    note.content_hash_field_offset += bytes.len();
                    note.path_field_offset += bytes.len();
                }
                ChangedInput {
                    path: path.clone(),
                    cache_path: path.clone(),
                    data: b"new bytes",
                    read_time: None,
                    content_hash: 100 + i as u64,
                    verified_time: Some(NoteTime { mtime_ns: 40 + i as u64, stamp: 50 + i as u32 }),
                    fields: Some((&note).try_into().unwrap()),
                }
            })
            .collect();
        std::fs::write(&cache, &bytes).unwrap();
        let session = open_for_output(&storage, &CacheMode::Path(cache.clone()), &output, 1, 1, 0, false).unwrap();
        let handles = CacheHandles::new(Some(&session));
        assert!(handles.commit().read().loaded().is_some());
        std::fs::write(&output, b"new output bytes").unwrap();
        let mut plan = ForeignChanges::new(CacheUpdatePlan::default(), files);
        if !invalid {
            let mut last = plan.files.pop().unwrap();
            plan.churn = Some(Churn { direct: names[..63].to_vec(), removed: vec![last.path.clone()], added: vec![] });
            bald_test_support_par::par(|par| commit_foreign_state(par, handles.commit(), &plan, &[], state));
            assert_eq!(std::fs::read(&cache).unwrap(), bytes, "removals require a manifest rebuild");
            let recorded = last.fields.take();
            plan.files.push(last);
            plan.churn = Some(Churn { direct: names.clone(), removed: vec![], added: vec![names[63].clone()] });
            bald_test_support_par::par(|par| commit_foreign_state(par, handles.commit(), &plan, &[], state));
            assert_eq!(std::fs::read(&cache).unwrap(), bytes, "no earlier row may land before an addition");
            plan.files[63].fields = recorded;
            plan.churn = None;
        }
        bald_test_support_par::par(|par| commit_foreign_state(par, handles.commit(), &plan, &[], state));
        let next_storage = LinkStorage::new();
        let loaded = load(&next_storage, &cache);
        if invalid {
            assert!(loaded.is_none_or(
                |loaded| loaded.output().identity() == original || loaded.output().identity().size == u64::MAX
            ));
            continue;
        }
        let loaded = loaded.unwrap();
        assert_eq!(loaded.elf_state, state);
        assert_eq!(loaded.output().identity(), stat_path(&output).unwrap().1);
        let mut notes = DecodedCacheNotes::decode(loaded.notes, loaded.notes_off).unwrap();
        for i in 0..64 {
            let note = notes.cursor.next_note().unwrap();
            assert_eq!((note.size, note.mtime_ns, note.stamp, note.content_hash), (9, 40 + i, 50 + i as u32, 100 + i));
        }
    }
}

#[test]
fn note_fields_require_a_complete_record_and_reject_mixed_offsets() {
    use bald_input_cache_notes::CacheNoteView;
    use bald_input_cache_patch::NoteFields;
    let mut note = CacheNoteView {
        path: "",
        size: 0,
        mtime_ns: 0,
        stamp: 0,
        content_hash: 0,
        size_field_offset: 8,
        mtime_field_offset: 16,
        content_hash_field_offset: 24,
        path_field_offset: 32,
    };
    let fields = NoteFields::try_from(&note).unwrap();
    assert_eq!((fields.size(), fields.mtime(), fields.hash()), (8, 16, 24));
    assert_eq!(NoteFields::at_record(usize::MAX - 32).unwrap().hash(), usize::MAX - 8);
    assert!(NoteFields::at_record(usize::MAX - 31).is_none());
    note.mtime_field_offset = 0;
    assert!(NoteFields::try_from(&note).is_err());
    note.mtime_field_offset = 16;
    note.content_hash_field_offset = 56;
    assert!(NoteFields::try_from(&note).is_err());
    note.size_field_offset = usize::MAX;
    assert!(NoteFields::try_from(&note).is_err());
}
