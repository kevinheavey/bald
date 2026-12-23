use bald_env::CacheMode;
use bald_fast_relink_commit::commit_null;
use bald_fast_relink_plan::NullUpdatePlan;
use bald_input_cache_format::{CacheHeader, load};
use bald_input_cache_io::stat_path;
use bald_input_cache_state::{CacheHandles, mark_output_restored, open_for_output};
use bald_input_storage::LinkStorage;

#[test]
fn restored_null_commits_the_new_file_identity() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("output");
    let cache = dir.path().join("cache");
    std::fs::write(&output, b"linked bytes").unwrap();
    let stat = bald_output_stat::stat_output(&output).unwrap();
    let (md, original) = (&stat.metadata, stat.identity);
    let storage = LinkStorage::new();
    let mut bytes = vec![0; CacheHeader::data_offset(0).unwrap()];
    CacheHeader {
        elf_state: None,
        code_root: bald_input_cache_format::CodeRoot::state_map([0; 16]),
        generation: bald_input_cache_format::Generation([0x19; 16]),
        entry_count: 0,
        args_hash: 1,
        rename_args_hash: 1,
        strict_churn: Default::default(),
        output: stat.cache_identity(),
        notes_offset: 0,
        notes_len: 0,
        build_id_offset: 0,
        build_id_len: 0,
        build_id_kind: 0,
        incremental: false,
        recent_relink: false,
        size_relocations: false,
    }
    .encode_into(storage.name_hash().keys(), &mut bytes);
    std::fs::write(&cache, bytes).unwrap();
    let session = open_for_output(&storage, &CacheMode::Path(cache.clone()), &output, 1, 1, 0, false).unwrap();
    let handles = CacheHandles::new(Some(&session));
    assert!(handles.commit().read().loaded().is_some());
    // A clonefile restoration has the old bytes and mtime but a new inode.
    // Keep the original alive so this also works on inode-reusing filesystems.
    std::fs::rename(&output, dir.path().join("original")).unwrap();
    std::fs::write(&output, b"linked bytes").unwrap();
    std::fs::File::options().write(true).open(&output).unwrap().set_modified(md.modified().unwrap()).unwrap();
    let restored = stat_path(&output).unwrap().1;
    assert_ne!(restored.inode, original.inode);
    mark_output_restored(handles.commit().read());
    bald_test_support_par::par(|par| {
        commit_null(par, handles.commit(), &NullUpdatePlan::new(Vec::new(), None, true, Vec::new()))
    })
    .unwrap();
    let next_storage = LinkStorage::new();
    let loaded = load(&next_storage, &cache).unwrap();
    let now = bald_output_stat::stat_output(&output).unwrap();
    let current = now.identity;
    assert_eq!(loaded.output().identity(), current);
    assert_eq!(loaded.out_ctime_ns, now.change_ns);
}
