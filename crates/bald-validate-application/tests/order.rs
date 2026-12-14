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

#[test]
fn mixed_builds_account_for_every_output_and_retry() {
    use bald_validate_application::build::{
        Artifact, Build,
        Status::{Cached, Interrupted, Published},
    };
    use bald_validate_application::seal_builds;

    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("builds.json");
    let events = vec![
        entry("first", Kind::Reset),
        entry("a0", Kind::Client),
        entry("b0", Kind::Client),
        entry("reset", Kind::Reset),
        entry("a1", Kind::Client),
        entry("b1", Kind::Client),
    ];
    let file = |target: &str, capture: &str, status, provider: Option<&str>| Artifact {
        output: tmp.path().join(target),
        sha256: bald_validate_capture::digest(capture.as_bytes()),
        capture: capture.into(),
        status,
        provider: provider.map(str::to_owned),
    };
    let builds = vec![
        Build {
            library: file("lib.so", "first", Published, None),
            clients: vec![file("a", "a0", Published, Some("first")), file("b", "b0", Published, Some("first"))],
        },
        Build {
            library: file("lib.so", "reset", Published, None),
            clients: vec![file("a", "a1", Published, Some("reset")), file("b", "b0", Interrupted, Some("first"))],
        },
        Build {
            library: file("lib.so", "reset", Cached, None),
            clients: vec![file("a", "a1", Cached, Some("reset")), file("b", "b1", Published, Some("reset"))],
        },
    ];
    for fault in 0..7 {
        let mut bad = builds.clone();
        let mut events = events.clone();
        match fault {
            0 => {
                bad[2].clients.remove(0);
            }
            1 => bad[2].clients[0].sha256 = bad[0].clients[0].sha256.clone(),
            2 => bad[2].clients[1].provider = Some("first".into()),
            3 => bad[2].library.capture = "first".into(),
            4 => bad[1].clients[1].provider = Some("reset".into()),
            5 => {
                bad[2].clients[1] = file("b", "b0", Cached, Some("first"));
                events.pop();
            }
            _ => {
                bad.pop();
                events.pop();
            }
        }
        assert!(seal_builds(&path, events, bad).is_err(), "fault {fault}");
        assert!(!path.exists());
    }
    let pin = seal_builds(&path, events.clone(), builds.clone()).unwrap();
    let mut cached = builds;
    cached[1].clients[1].status = Cached;
    std::fs::remove_file(&path).unwrap();
    seal_builds(&path, events, cached).unwrap();
    assert!(replay(&path, &pin).unwrap_err().contains("history: SHA-256 mismatch"));
}
