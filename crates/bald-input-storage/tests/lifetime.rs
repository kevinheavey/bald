use bald_input_storage::LinkStorage;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn arena_accounting_is_opt_in_and_link_local() {
    let counter = Arc::new(bald_arena_counter::ArenaCounter::new());
    let measured = LinkStorage::new().with_arena_counter(counter.clone());
    measured.with_arena(|arena| {
        let _ = arena.alloc(13);
        let _ = arena.alloc(7);
    });
    assert_eq!(counter.total(), 20);
    let ordinary = LinkStorage::new();
    ordinary.with_arena(|arena| {
        let _ = arena.alloc(64);
    });
    assert_eq!(counter.total(), 20);
}

#[test]
fn arena_box_runs_nested_destructors_when_link_storage_drops() {
    struct Probe(Arc<AtomicUsize>);
    impl Drop for Probe {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    let drops = Arc::new(AtomicUsize::new(0));
    {
        let storage = LinkStorage::new();
        let _probe = storage.with_arena(|arena| arena.boxed(Probe(drops.clone())));
        assert_eq!(drops.load(Ordering::Relaxed), 0);
    }
    assert_eq!(drops.load(Ordering::Relaxed), 1);
}

#[test]
fn arena_box_can_be_destroyed_by_a_different_thread() {
    struct Probe(Arc<bald_par::Mutex<Option<std::thread::ThreadId>>>);
    impl Drop for Probe {
        fn drop(&mut self) {
            self.0.with(|id| *id = Some(std::thread::current().id()));
        }
    }
    let dropped_on = Arc::new(bald_par::Mutex::new(None));
    let storage = LinkStorage::new();
    storage.with_arena(|arena| {
        arena.boxed(Probe(dropped_on.clone()));
    });
    let thread = std::thread::spawn(move || {
        drop(storage);
        std::thread::current().id()
    })
    .join()
    .unwrap();
    assert_eq!(dropped_on.with(|id| *id), Some(thread));
}

#[test]
fn lto_member_offsets_preserve_native_bytes_and_end_with_the_link() {
    let storage = LinkStorage::new();
    let name = "x.a(member.o)".to_owned();
    storage.note_native_name(&name, b"native-\xff.a(member.o)".to_vec(), 10);
    storage.note_lto_archive_member(&name, 3, 88);
    let metadata = bald_input_origin::native::get(&name).unwrap();
    assert_eq!(metadata.bytes, b"native-\xff.a(member.o)");
    assert_eq!(metadata.archive_len, 10);
    assert_eq!(metadata.lto_member, Some((3, 88)));
    drop(metadata);
    drop(storage);
    assert!(bald_input_origin::native::get(&name).is_none());
}

#[test]
fn borrowed_records_expire_before_the_last_storage_owner() {
    let storage = LinkStorage::new();
    let last = storage.clone();
    {
        let text = String::from("member");
        let name = text.as_str();
        let record = storage.with_arena(|arena| arena.boxed_no_drop((name, AtomicUsize::new(1))));
        assert_eq!(record.0, name);
        assert_eq!(*record.1.get_mut(), 1);
        let retained = storage.retain_no_drop((name, AtomicUsize::new(2)));
        assert_eq!(retained.0, name);
        assert_eq!(retained.1.load(Ordering::Relaxed), 2);
        let mut rows = Vec::with_capacity(8);
        rows.push(name);
        let base = rows.as_ptr();
        let slice = storage.retain_copy_slice(rows);
        assert_eq!(slice.as_ptr(), base);
        assert_eq!(slice, [name]);
        assert!(storage.retain_copy_slice(Vec::<&str>::new()).is_empty());
    }
    drop(storage);
    std::thread::spawn(move || drop(last)).join().unwrap();
}
