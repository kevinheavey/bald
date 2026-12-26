use super::{FileRecord, MemberKind, MemberRecord, ObjectRecord, Saved, SectionRecord, Snapshot};
use bald_macho_patch_snapshot::loading::Loading;

#[derive(Clone, Copy)]
struct Linked {
    name: &'static str,
    member: u64,
    section: u64,
    windows: u64,
}

fn fresh(linked: Linked, unused: &str, content: u64) -> Snapshot {
    let member = |name: &str, content, kind| MemberRecord {
        name: name.into(),
        content,
        kind,
        loading: Loading::UNKNOWN,
        providers: Default::default(),
    };
    let section =
        SectionRecord { content: linked.section, windows: linked.windows, patchable: true, atoms: Default::default() };
    let object = ObjectRecord { structure: std::num::NonZeroU64::new(1), sections: vec![section] };
    let file = FileRecord {
        path: "x.a".into(),
        archive: true,
        members: vec![
            member(linked.name, linked.member, MemberKind::Linked(object)),
            member(unused, content, MemberKind::Unlinked { symbols: u64::MAX }),
        ],
    };
    Snapshot { files: vec![file], direct_files: vec![Some(0)], generation: [42; 16], ..Default::default() }
}

#[test]
fn refused_edits_restore_the_last_accepted_archive_before_retry() {
    let initial = Linked { name: "a.o", member: 1, section: 2, windows: 3 };
    let before = fresh(initial, "u.o", 4).encode();
    let mut snapshot = Snapshot::decode(&before).unwrap();
    let accepted = Linked { name: "b.o", member: u64::MAX, section: 0, windows: 1 << 63 };
    let intermediate = Linked { name: "c.o", member: 0, section: u64::MAX, windows: 1 };
    let last = Linked { name: "d.o", member: 5, section: 6, windows: 7 };

    let change = |trial: &mut Saved<'_>, next: Linked| {
        let mut file = trial.edit(0);
        let mut linked = file.members_mut().next().unwrap();
        linked.rename(next.name.into());
        linked.set_content(next.member);
        linked.object().unwrap().sections_mut().next().unwrap().update(next.section, next.windows);
    };
    let mut trial = Saved::new(&mut snapshot);
    change(&mut trial, accepted);
    let committed = fresh(accepted, "u.o", 4).encode();
    assert_eq!(trial.pass().encode(), committed);

    let mut trial = Saved::new(&mut snapshot);
    change(&mut trial, intermediate);
    assert_eq!(trial.snapshot().encode(), fresh(intermediate, "u.o", 4).encode());
    change(&mut trial, last);
    let mut file = trial.edit(0);
    let mut unused = file.members_mut().nth(1).unwrap();
    unused.rename("v.o".into());
    assert!(matches!(unused.object(), Err(u64::MAX)));
    assert_eq!(trial.snapshot().encode(), fresh(last, "v.o", 4).encode());
    trial.restore();
    assert_eq!(snapshot.encode(), committed);

    let mut trial = Saved::new(&mut snapshot);
    let mut file = trial.edit(0);
    let mut unused = file.members_mut().nth(1).unwrap();
    unused.set_content(u64::MAX);
    let after = trial.pass().encode();
    assert_eq!(after, fresh(accepted, "u.o", u64::MAX).encode());
    assert_eq!(Snapshot::decode(&after).unwrap().encode(), after);
}
