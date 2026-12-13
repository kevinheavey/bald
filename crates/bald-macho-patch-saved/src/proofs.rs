//! Mach-O snapshot records after a refused archive patch and the next trial.
//! Supply the decoded member, selection digests and refusal decision.
//! Exercise the real record accessors, undo log and handoff to the caller.
use super::{FileRecord, MemberKind, MemberRecord, Saved, Snapshot};
use bald_macho_patch_snapshot::loading::Loading;

fn archive(name: &str, content: u64, symbols: u64) -> Snapshot {
    let member = MemberRecord {
        name: name.into(),
        content,
        loading: Loading::UNKNOWN,
        providers: Default::default(),
        kind: MemberKind::Unlinked { symbols },
    };
    let file = FileRecord { path: "x".into(), archive: true, members: vec![member] };
    Snapshot { files: vec![file], ..Default::default() }
}

// A fresh decode depends on the selected input alone, never the undo log.
fn check(snapshot: &Snapshot, expected: u64, name: &str, symbols: u64) {
    let [file] = snapshot.files.as_slice() else { panic!("archive lost") };
    assert!(file.archive && file.path == "x");
    let [member] = file.members.as_slice() else { panic!("member lost") };
    assert_eq!(member.content, expected);
    assert_eq!(member.name, name);
    assert_eq!(member.loading, Loading::UNKNOWN);
    assert!(member.providers.as_slice().is_empty());
    assert!(matches!(member.kind, MemberKind::Unlinked { symbols: s } if s == symbols));
}

#[kani::proof]
#[kani::unwind(3)]
fn refused_archive_edits_leave_a_clean_snapshot_for_retry() {
    let (old, intermediate): (u64, u64) = kani::any();
    let symbols = kani::any();
    let mut snapshot = std::mem::ManuallyDrop::new(archive("c", intermediate, symbols));
    // The prestate of restore after two saves of the same archive. The
    // last rename happened before the selection digest check failed.
    let saved = |name: &str, content| (0, vec![(String::from(name), content, vec![])]);
    let trial = Saved { snapshot: &mut snapshot, files: vec![saved("a", old), saved("b", intermediate)] };
    trial.restore();
    check(&snapshot, old, "a", symbols);

    // A compatible retry changes only the content. The original name
    // must survive both the refusal above and the accepted handoff.
    let retry: u64 = kani::any();
    let mut trial = Saved::new(&mut snapshot);
    trial.files.reserve_exact(1);
    let mut file = trial.edit(0);
    let mut member = file.members_mut().next().unwrap();
    let Err(previous) = member.object() else { panic!("unexpected linked object") };
    assert_eq!(previous, symbols);
    member.set_content(retry);
    check(trial.pass(), retry, "a", symbols);
    kani::cover!(old != intermediate && old != retry && retry != intermediate, "retry after two refused edits");
    kani::cover!(old == intermediate && old != 0 && retry == 0, "change only the name before refusal");
}

// Check each transition building the two undo rows used above. The
// second starts with an existing row that must remain untouched.
#[kani::proof]
#[kani::unwind(3)]
fn each_archive_save_preserves_the_prior_record_and_earlier_log() {
    let (old, intermediate, symbols): (u64, u64, u64) = kani::any();
    let later: bool = kani::any();
    let (name, prior) = if later { ("b", intermediate) } else { ("a", old) };
    let mut snapshot = std::mem::ManuallyDrop::new(archive(name, prior, symbols));
    let mut trial = Saved::new(&mut snapshot);
    trial.files.reserve_exact(2);
    if later {
        trial.files.push((0, vec![("a".into(), old, vec![])]));
    }
    let mut file = trial.edit(0);
    let mut member = file.members_mut().next().unwrap();
    let next = if later { "c" } else { "b" };
    member.rename(next.into());
    let Err(previous) = member.object() else { panic!("unexpected linked object") };
    assert_eq!(previous, symbols);
    // A changed selection digest refuses the second edit after rename,
    // before installing the next content hash.
    if !later {
        member.set_content(intermediate);
    }
    check(trial.snapshot(), intermediate, next, symbols);
    assert_eq!(trial.files.len(), if later { 2 } else { 1 });
    let row = |index: usize, expected: u64, expected_name: &str| {
        let (file, members) = &trial.files[index];
        assert_eq!(*file, 0);
        let [(saved_name, content, sections)] = members.as_slice() else { panic!("missing member") };
        assert_eq!(*content, expected);
        assert_eq!(saved_name, expected_name);
        assert!(sections.is_empty());
    };
    row(0, old, "a");
    if later {
        row(1, intermediate, "b");
    }
    kani::cover!(!later && old != intermediate, "first edit changes content");
    kani::cover!(later && old != intermediate, "second edit saves the first edit");
}
