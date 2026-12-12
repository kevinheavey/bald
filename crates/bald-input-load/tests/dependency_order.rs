use bald_input_cache_state::CacheHandles;
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use std::path::{Path, PathBuf};

fn context(storage: &LinkStorage, dependencies: bool) -> InputContext<'_> {
    let cache = CacheHandles::new(None);
    InputContext::new(storage, cache.recorder(), dependencies, false, None)
}
#[test]
fn direct_dependency_order_survives_out_of_order_reads_and_duplicate_inputs() {
    let storage = LinkStorage::new();
    let reporting = context(&storage, true);
    reporting.note_dependency_inputs([Path::new("b.o"), Path::new("a.o"), Path::new("b.o")]);
    for path in ["a.o", "b.o", "b.o"] {
        reporting.dependency_ledger().record(Path::new(path));
    }
    assert_eq!(reporting.dependencies(), [PathBuf::from("b.o"), PathBuf::from("a.o")]);
    let disabled = context(&storage, false);
    disabled.note_dependency_inputs(std::iter::from_fn(|| panic!("disabled reporting must not visit paths")));
    assert!(disabled.dependencies().is_empty());
}
#[test]
fn direct_dependency_order_uses_the_loaders_remap_position() {
    let storage = LinkStorage::new();
    let cache = CacheHandles::new(None);
    let context = InputContext::new(
        &storage,
        cache.recorder(),
        true,
        false,
        Some(Box::new(|path, position| Some(PathBuf::from(format!("{}.mapped{position}", path.display()))))),
    );
    context.note_dependency_inputs([Path::new("b.o"), Path::new("a.o")]);
    context.dependency_ledger().record(Path::new("a.o.mapped0"));
    context.dependency_ledger().record(Path::new("b.o.mapped0"));
    assert_eq!(context.dependencies(), [PathBuf::from("b.o.mapped0"), PathBuf::from("a.o.mapped0")]);
}
