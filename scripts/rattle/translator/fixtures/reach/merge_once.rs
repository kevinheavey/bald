// The real 8-byte reference seed and 32-byte PreparedOffsetMap. All
// readers race to build the same large map and use its published result.
use bald_input_storage::LinkStorage;
use bald_layout_merge_types::{FragMap, LazyFrags, MergeFrag, OutputSectionId};
use std::sync::atomic::{AtomicUsize, Ordering};

fn main() {
    for workers in [1, 2, 4] {
        for compact in [false, true] {
            let storage = LinkStorage::new();
            let mut fragments = Vec::new();
            for i in 0..70000u32 {
                fragments.push(MergeFrag { in_off: i, out_off: 3 * i, len: 1, owned: true, shard: 0 });
            }
            let calls = AtomicUsize::new(0);
            let lazy = LazyFrags::new(fragments.len(), Some(fragments[0]), || {
                assert_eq!(calls.fetch_add(1, Ordering::SeqCst), 0);
                (fragments.as_slice(), None)
            });
            // SAFETY: all readers join before fragments or calls die. The
            // closure holds only borrows, never accessed in destruction.
            let lazy = unsafe { storage.retain_borrowed(lazy) };
            let section = OutputSectionId::from_u32(0);
            let map = FragMap::lazy(&storage, section, lazy, compact, true);
            let twin = map.duplicate(&storage);
            let eager = FragMap::new(&storage, section, &fragments, compact);
            assert_eq!(map.fragment_count(), fragments.len());
            assert_eq!(calls.load(Ordering::Relaxed), 0);
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            let entered = AtomicUsize::new(0);
            let answers = bald_par::Par::broadcast(&pool, |_, context| {
                entered.fetch_add(1, Ordering::AcqRel);
                while entered.load(Ordering::Acquire) != workers {
                    std::hint::spin_loop();
                }
                let view = if context.index() % 2 == 0 { &map } else { &twin };
                let prepared = view.prepare_offset_map();
                for offset in (0..70003).step_by(31).chain([69999, 70000, u64::MAX]) {
                    let expected = eager.map_offset(offset).ok();
                    assert_eq!(view.map_offset_prepared(prepared, offset).ok(), expected);
                    assert_eq!(view.map_offset(offset).ok(), expected);
                }
                context.index()
            });
            assert_eq!(answers.len(), workers);
            assert_eq!(calls.load(Ordering::SeqCst), 1);
        }
    }
    println!("lazy fragment maps checked");
}
