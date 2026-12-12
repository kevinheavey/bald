#[test]
fn dependency_notes_keep_the_original_open_order() {
    let mut notes = ["a.o", "z.o", "m.o", "a.o"];
    bald_input_cache_notes::sort_notes(&mut notes, &[], |path| path);
    assert_eq!(notes, ["a.o", "a.o", "m.o", "z.o"]);
    let order = ["z.o", "a.o", "m.o"].map(std::path::PathBuf::from);
    bald_input_cache_notes::sort_notes(&mut notes, &order, |path| path);
    assert_eq!(notes, ["z.o", "a.o", "a.o", "m.o"]);
}

#[test]
fn earliest_observation_wins_and_unranked_paths_follow_in_name_order() {
    use bald_input_cache_notes::dependencies::Ledger;
    use std::path::{Path, PathBuf};
    let ledger = Ledger::new(true);
    for name in ["second", "z", "first", "a", "first", "later"] {
        ledger.record(Path::new(name));
    }
    let first = ledger.begin_batch();
    let later = ledger.begin_batch();
    ledger.note(Path::new("first"), (later, 1));
    ledger.note(Path::new("later"), (later, 0));
    ledger.note(Path::new("first"), (first, 1));
    ledger.note(Path::new("second"), (first, 1));
    assert_eq!(ledger.snapshot(), ["first", "second", "later", "a", "z"].map(PathBuf::from));
}
