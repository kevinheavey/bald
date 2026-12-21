use bald_input_cache_index::{Decision, Index};

#[test]
fn one_worker_decodes_large_tables_on_the_caller() {
    bald_execution::set_explicit_workers(Some(1));
    let caller = std::thread::current().id();
    let index = Index::decoded(
        16_384,
        |row| {
            assert_eq!(std::thread::current().id(), caller);
            Decision::Index((b"same".as_slice(), row))
        },
        |_| {},
    )
    .unwrap();
    bald_execution::set_explicit_workers(None);
    assert_eq!(index.get("same"), Some(&16_383));
}
