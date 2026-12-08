use bald_input_cache_notes::dependencies::Ledger;
use std::path::{Path, PathBuf};

#[test]
fn readers_get_appended_paths_and_restart_after_rewrites() {
    let ledger = Ledger::new(true);
    let mut cursor = None;
    ledger.record(Path::new("a.obj"));
    assert_eq!(ledger.paths_since(&mut cursor), (true, vec![PathBuf::from("a.obj")]));
    assert_eq!(ledger.paths_since(&mut cursor), (false, Vec::new()));
    ledger.record(Path::new("b.obj"));
    ledger.note(Path::new("b.obj"), (0, 0));
    assert_eq!(ledger.paths_since(&mut cursor), (false, vec![PathBuf::from("b.obj")]));
    // Forgetting rewrites what was read: the reader starts over.
    ledger.forget(&[PathBuf::from("a.obj")]);
    assert_eq!(ledger.paths_since(&mut cursor), (true, vec![PathBuf::from("b.obj")]));

    let disabled = Ledger::new(false);
    let mut cursor = None;
    assert_eq!(disabled.paths_since(&mut cursor), (true, Vec::new()));
    assert_eq!(disabled.paths_since(&mut cursor), (false, Vec::new()));
}
