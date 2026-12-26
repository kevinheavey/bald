use bald_wasm_incr_snapshot::{FileKind, FileRecord, MemberKind, MemberRecord, Snapshot, Stored, follow};
use bald_wasm_incr_state::offsets::Reference;
use bald_wasm_incr_state::stamp::OutputStamp;

fn sample(n: usize) -> Snapshot {
    let offsets = (0..n).map(|body| Reference::from_words([7, body as u64, u64::MAX, 1, 4]).unwrap()).collect();
    let member = MemberRecord { name: "one.o".into(), content: 3, kind: MemberKind::Unlinked { definitions: 9 } };
    Snapshot {
        output: OutputStamp::from_words([1; 5]),
        code_offsets: true,
        offsets,
        customs: vec![1, 7],
        files: vec![
            FileRecord { path: "lib.a".into(), kind: FileKind::Archive, members: vec![member] },
            FileRecord { path: "ext.a".into(), kind: FileKind::Opaque, members: Vec::new() },
        ],
    }
}

#[test]
fn updating_names_and_member_hashes_matches_reencoding_the_offset_table() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("patch");
    for n in [0, 1, 6, 12, 409, 410, 100_000] {
        let mut state = sample(n);
        state.save(&path).unwrap();
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let inode = || std::os::unix::fs::MetadataExt::ino(&path.metadata().unwrap());
        for (i, name) in ["new.a", "longer-name.a", "c.a", "d.a"].into_iter().enumerate() {
            let next = OutputStamp::from_words([i as u64 + 2; 5]);
            let rename = [(state.files[0].path.clone(), name.to_owned())];
            let stored = Stored::read(&path).unwrap();
            let mut view = stored.view().unwrap();
            let content = 21 + i as u64;
            view.rename(&rename);
            view.files[0].members[0].content = content;
            let update = view.changed_files();
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            let previous = inode();
            stored.save(&path, next, update).unwrap();
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            if rename[0].0.len() == name.len() {
                assert_eq!(previous, inode());
            }
            state.output = next;
            state.rename(&rename);
            state.files[0].members[0].content = content;
            assert!(std::fs::read(&path).unwrap() == state.encode());
        }
    }
}

#[test]
fn a_reader_keeps_the_old_records_across_renames_and_restamps() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("patch");
    let mut state = sample(10_000);
    state.save(&path).unwrap();
    let held = Stored::read(&path).unwrap();
    let original = state.encode();
    let rename = [("lib.a".into(), "ext.a".into()), ("ext.a".into(), "lib.a".into())];
    let after = OutputStamp::from_words([2; 5]);
    follow(&path, state.output, after, &rename);
    state.output = after;
    state.rename(&rename);
    assert!(std::fs::read(&path).unwrap() == state.encode());
    assert!(held.view().unwrap().expand().encode() == original);
    let held = Stored::read(&path).unwrap();
    let renamed = state.encode();
    let last = OutputStamp::from_words([3; 5]);
    follow(&path, after, last, &[]);
    state.output = last;
    assert!(std::fs::read(&path).unwrap() == state.encode());
    assert!(held.view().unwrap().expand().encode() == renamed);
    drop(held);
    follow(&path, after, last, &[]);
    assert!(!path.exists());
}
