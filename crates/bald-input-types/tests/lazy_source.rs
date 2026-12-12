use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, LazyKind, LazyRowSource, LazyRows};
fn symbol() -> GsymMeta {
    GsymMeta { len: 1, flags: 0, h: 0, c: 0 }.with_kind(LazyKind::StrongDef)
}
#[test]
#[should_panic(expected = "incomplete deferred symbol table")]
fn missing_record_cannot_leave_an_arena_slot_unwritten() {
    LazyRowSource::new(&LinkStorage::new(), &[], b"a", &[symbol()]);
}
#[test]
#[should_panic(expected = "incomplete deferred symbol table")]
fn trailing_bytes_are_rejected() {
    LazyRowSource::new(&LinkStorage::new(), &[0; 25], b"a", &[symbol()]);
}
#[test]
fn materialization_reuses_the_rows() {
    let storage = LinkStorage::new();
    let meta = [symbol()];
    let source = LazyRowSource::new(&storage, &[0; 24], b"a", &meta);
    let rows = LazyRows::Deferred(&source);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows.rows()[0].name(), b"a");
    assert!(std::ptr::eq(rows.rows(), rows.rows()));
}
