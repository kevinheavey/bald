use bald_validate_application::{Event, Kind, replay, seal};
use std::process::Command;

fn entry(name: &str, kind: Kind) -> Event {
    Event { name: name.to_owned(), pin: bald_validate_capture::digest(name.as_bytes()), kind }
}

#[test]
fn trusted_pin_covers_missing_or_reordered_publications_and_roles() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("history.json");
    let original = vec![
        entry("cold", Kind::Reset),
        entry("app", Kind::Client),
        entry("move", Kind::Moved),
        entry("move2", Kind::Moved),
        entry("recover", Kind::Reset),
    ];
    let pin = seal(&path, original.clone()).unwrap();
    assert!(replay(&path, &pin).unwrap_err().contains("missing capture directory"));
    let mut missing = original.clone();
    missing.remove(2);
    let mut swapped = original.clone();
    swapped.swap(2, 3);
    let mut reset = original.clone();
    reset[2].kind = Kind::Reset;
    let mut repinned = original;
    repinned[2].pin = repinned[3].pin.clone();
    for events in [missing, swapped, reset, repinned] {
        std::fs::remove_file(&path).unwrap();
        seal(&path, events).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_bald-validate-application")).arg(&path).arg(&pin).output().unwrap();
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("history: SHA-256 mismatch"), "{out:?}");
    }
}

#[test]
fn no_op_binds_the_last_library_even_after_linking_a_client() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("history.json");
    let mut events =
        vec![entry("library", Kind::Reset), entry("client", Kind::Client), entry("restart", Kind::Unchanged)];
    events[2].pin = events[1].pin.clone();
    assert!(seal(&path, events.clone()).unwrap_err().contains("expected unchanged"));
    events[2].pin = events[0].pin.clone();
    seal(&path, events).unwrap();
}

#[test]
fn ambiguous_or_out_of_tree_capture_names_are_rejected() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("history.json");
    for name in ["lib", "../outside", "sub/file", ".", ""] {
        let events = vec![entry("lib", Kind::Reset), entry(name, Kind::Client)];
        assert!(seal(&path, events).unwrap_err().contains("directory names"));
        assert!(!path.exists());
    }
}
