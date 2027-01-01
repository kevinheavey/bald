// Invoke the public API with the real derived store. The temporary
// directory is unique to this run and every fixture gets its own log.
fn execute(out: &mut Vec<u8>, index: usize, par: &Par, level: u8, data: &[u8], ids: &[Id], entries: Vec<Entry>) {
    use bald_debug_compress::reuse::Cache;
    use bald_env::CacheMode;
    use bald_input_cache_state::{CacheHandles, open_for_output};
    use bald_relink_reuse::{ReuseStore, Session};
    use std::path::Path;
    let storage = bald_input_storage::LinkStorage::new();
    let mode = CacheMode::Path(format!("cache-{index}").into());
    let session = open_for_output(&storage, &mode, Path::new("out"), 1, 1, 1, true).unwrap();
    let read = CacheHandles::new(Some(&session)).recorder().read();
    let kind = ReuseStore::ElfCompression;
    if !entries.is_empty() {
        let seed = Session::open_proven(read, kind).unwrap();
        assert!(!seed.warm);
        for (id, data) in &entries {
            seed.record(*id, data);
        }
        seed.save_current();
        let check = Session::open_proven(read, kind).unwrap();
        assert!(check.warm);
        for (id, data) in &entries {
            assert_eq!(&*check.retained(*id).unwrap(), data.as_slice());
        }
    }
    let cache = Cache::new(read, false, kind, true);
    let stream = if level == 255 {
        cache.zstd_parts(par, data)
    } else {
        cache.zlib_parts(par, data, level)
    };
    assert_eq!(stream.len(), 1);
    blob(out, &stream[0]);
    drop(cache);
    let current = Session::open_proven(read, kind).unwrap();
    assert!(current.warm);
    for (id, _) in &entries {
        if !ids.contains(id) {
            assert!(current.retained(*id).is_none());
        }
    }
    for &id in ids {
        out.extend_from_slice(&id);
        blob(out, current.retained(id).as_deref().unwrap_or_default());
    }
}
