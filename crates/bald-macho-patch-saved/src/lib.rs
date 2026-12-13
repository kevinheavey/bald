//! What a Mach-O patch proof changes of a snapshot's records, saved so
//! that a refused proof can hand the general placer the snapshot as it was
//! decoded instead of its decoding it again.
use bald_macho_patch_snapshot::{FileRecord, MemberKind, MemberRecord, ObjectRecord, SectionRecord, Snapshot};

type SavedMember = (String, u64, Vec<(u64, u64)>);

/// Recoverable edits belong to one snapshot. Consuming the trial to
/// sign or rename the snapshot relinquishes the right to restore it.
///
/// ```compile_fail,E0382
/// fn sign(trial: bald_macho_patch_saved::Saved<'_>) {
///     let snapshot = trial.pass();
///     trial.restore();
/// }
/// ```
pub struct Saved<'a> {
    snapshot: &'a mut Snapshot,
    files: Vec<(usize, Vec<SavedMember>)>,
}

/// Only fields captured by the log are writable. Neither the file order
/// nor either nested vector can change while a trial is recoverable.
///
/// ```compile_fail,E0596
/// fn reorder(mut trial: bald_macho_patch_saved::Saved<'_>) {
///     trial.edit(0).members.swap(0, 1);
/// }
/// ```
pub struct Edit<'a, T>(&'a mut T);
impl<T> std::ops::Deref for Edit<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        self.0
    }
}
impl Edit<'_, FileRecord> {
    pub fn members_mut(&mut self) -> impl ExactSizeIterator<Item = Edit<'_, MemberRecord>> {
        self.0.members.iter_mut().map(Edit)
    }
}
impl Edit<'_, MemberRecord> {
    pub fn rename(&mut self, name: String) {
        self.0.name = name;
    }
    pub fn set_content(&mut self, content: u64) {
        self.0.content = content;
    }
    pub fn object(&mut self) -> Result<Edit<'_, ObjectRecord>, u64> {
        match &mut self.0.kind {
            MemberKind::Unlinked { symbols } => Err(*symbols),
            MemberKind::Linked(object) => Ok(Edit(object)),
        }
    }
}
impl Edit<'_, ObjectRecord> {
    pub fn sections_mut(&mut self) -> impl ExactSizeIterator<Item = Edit<'_, SectionRecord>> {
        self.0.sections.iter_mut().map(Edit)
    }
}
impl Edit<'_, SectionRecord> {
    pub fn update(&mut self, content: u64, windows: u64) {
        (self.0.content, self.0.windows) = (content, windows);
    }
}
impl<'a> Saved<'a> {
    pub fn new(snapshot: &'a mut Snapshot) -> Self {
        Self { snapshot, files: Vec::new() }
    }

    pub fn snapshot(&self) -> &Snapshot {
        self.snapshot
    }

    pub fn pass(self) -> &'a mut Snapshot {
        self.snapshot
    }

    pub fn edit(&mut self, index: usize) -> Edit<'_, FileRecord> {
        let file = &mut self.snapshot.files[index];
        let sections = |member: &MemberRecord| match &member.kind {
            MemberKind::Linked(object) => {
                object.sections.iter().map(|section| (section.content, section.windows)).collect()
            }
            MemberKind::Unlinked { .. } => Vec::new(),
        };
        let members =
            file.members.iter().map(|member| (member.name.clone(), member.content, sections(member))).collect();
        self.files.push((index, members));
        Edit(file)
    }

    /// Restore in reverse order, including repeated edits of one file.
    pub fn restore(self) {
        let snapshot = self.snapshot;
        for (index, members) in self.files.into_iter().rev() {
            for (member, (name, content, sections)) in snapshot.files[index].members.iter_mut().zip(members) {
                (member.name, member.content) = (name, content);
                if let MemberKind::Linked(object) = &mut member.kind {
                    for (section, (content, windows)) in object.sections.iter_mut().zip(sections) {
                        (section.content, section.windows) = (content, windows);
                    }
                }
            }
        }
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod history;

#[cfg(test)]
mod tests {
    #[test]
    fn a_refused_proof_restores_the_records_it_changed() {
        use super::Saved;
        use bald_macho_patch_snapshot::loading::Loading;
        use bald_macho_patch_snapshot::{FileRecord, MemberKind, MemberRecord, ObjectRecord, SectionRecord, Snapshot};
        let member = |name: &str, content| MemberRecord {
            name: name.into(),
            content,
            loading: Loading::UNKNOWN,
            providers: Default::default(),
            kind: MemberKind::Linked(ObjectRecord {
                structure: std::num::NonZeroU64::new(7),
                sections: vec![SectionRecord { content: 3, windows: 4, patchable: true, atoms: Vec::new() }],
            }),
        };
        let file = |path: &str| FileRecord {
            path: path.into(),
            archive: true,
            members: vec![
                member("a.o", 1),
                MemberRecord { kind: MemberKind::Unlinked { symbols: 9 }, ..member("b.o", 2) },
            ],
        };
        let mut snapshot = Snapshot { files: vec![file("x.a"), file("y.a")], ..Default::default() };
        let before = snapshot.encode();
        // A refusal on the third edit must undo both changes to file 1.
        let mut saved = Saved::new(&mut snapshot);
        for index in [1, 0, 1] {
            let mut file = saved.edit(index);
            let mut member = file.members_mut().next().unwrap();
            member.rename("c.o".into());
            member.set_content(5);
            if let Ok(mut object) = member.object() {
                object.sections_mut().next().unwrap().update(6, 8);
            }
        }
        saved.restore();
        assert_eq!(snapshot.encode(), before);
        let mut saved = Saved::new(&mut snapshot);
        saved.edit(0).members_mut().next().unwrap().set_content(10);
        assert_eq!(saved.pass().files[0].members[0].content, 10);
    }
}
