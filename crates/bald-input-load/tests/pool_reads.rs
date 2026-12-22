#![cfg(target_os = "linux")]

use bald_input_cache_state::CacheHandles;
use bald_input_load::{InputContext, mmap_resolved_input, shared};
use bald_input_storage::LinkStorage;
use std::io::Write as _;

#[test]
fn late_expansion_pool_limits_reads_without_widening_large_links() {
    let mut file = tempfile::NamedTempFile::new().unwrap();
    let contents = vec![0x67; 96 << 10];
    file.write_all(&contents).unwrap();
    let metadata = file.as_file().metadata().unwrap();
    let load = |workers, total, update, known, mapped| {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let storage = LinkStorage::new();
            let cache = CacheHandles::new(None);
            let context =
                InputContext::new(&storage, cache.recorder(), false, false, None).with_read_cutoff(total, None);
            if update {
                context.limit_reads_to_pool(par);
            }
            let size = (known, Some(contents.len()));
            let (bytes, _) = mmap_resolved_input(par, &context, file.path(), size, false, 0).unwrap();
            assert_eq!(bytes, contents);
            assert_eq!(shared::mapped_bytes(&context, &metadata).is_some(), mapped);
        });
    };
    // Both a measured length and a thin archive's size hint obey the limit.
    for known in [false, true] {
        load(2, None, false, known, false);
        load(2, None, true, known, true);
        load(17, None, true, known, false);
        load(17, Some(4 << 30), true, known, true);
    }
}
