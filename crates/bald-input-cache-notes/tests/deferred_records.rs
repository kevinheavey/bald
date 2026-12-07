use bald_input_cache_notes::dependencies::Ledger;
use std::path::{Path, PathBuf};

#[test]
fn reads_ahead_record_nothing_until_their_inputs_are_used_in_order() {
    let ledger = Ledger::new(true);
    // Reads ahead, out of order: nothing is recorded yet.
    let ((), second) = ledger.deferring(|| ledger.record(Path::new("second.obj")));
    let ((), first) = ledger.deferring(|| ledger.record(Path::new("first.obj")));
    assert_eq!(first, [PathBuf::from("first.obj")]);
    assert!(ledger.snapshot().is_empty());
    // After a deferral, this thread records at once again.
    ledger.record(Path::new("direct.obj"));
    // The reader records what it uses, in the order it uses it.
    for path in first.iter().chain(&second) {
        ledger.record(path);
    }
    assert_eq!(ledger.snapshot(), ["direct.obj", "first.obj", "second.obj"].map(PathBuf::from));

    let disabled = Ledger::new(false);
    let ((), deferred) = disabled.deferring(|| disabled.record(Path::new("unused.obj")));
    assert!(deferred.is_empty() && disabled.snapshot().is_empty());
}
