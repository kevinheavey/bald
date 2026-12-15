use bald_input_types::{FileId, InputSectionId};
use bald_layout_bin_merge_core::MergeInputId;

/// Merge inputs by file, each file's sorted by section: a lookup is a short
/// binary search instead of a slot for every input section of the link.
pub(super) struct MergeIndex {
    starts: Vec<u32>,
    sections: Vec<(u32, MergeInputId)>,
}

impl MergeIndex {
    pub(super) fn new(files: usize, sections: impl Iterator<Item = InputSectionId>) -> Self {
        let mut keyed: Vec<(u32, u32, MergeInputId)> = (sections.enumerate())
            .map(|(si, id)| (id.file().get(), id.section().get(), MergeInputId::from_usize_unchecked(si)))
            .collect();
        keyed.sort_unstable_by_key(|&(file, shndx, _)| (file, shndx));
        let mut starts = vec![0u32; files + 1];
        for &(file, _, _) in &keyed {
            starts[file as usize + 1] += 1;
        }
        for file in 0..files {
            starts[file + 1] += starts[file];
        }
        let sections = keyed.into_iter().map(|(_, shndx, id)| (shndx, id)).collect();
        Self { starts, sections }
    }

    fn file(&self, file: FileId) -> &[(u32, MergeInputId)] {
        let file = file.index();
        &self.sections[self.starts[file] as usize..self.starts[file + 1] as usize]
    }

    pub(super) fn get(&self, id: InputSectionId) -> Option<MergeInputId> {
        let sections = self.file(id.file());
        let at = sections.binary_search_by_key(&id.section().get(), |&(s, _)| s).ok()?;
        Some(sections[at].1)
    }
}

#[test]
fn lookup_preserves_input_order_across_files_and_empty_gaps() {
    let a = InputSectionId::from_u32(2, 7);
    let b = InputSectionId::from_u32(0, 7);
    let c = InputSectionId::from_u32(0, 3);
    let index = MergeIndex::new(3, [a, b, c].into_iter());
    for (expected, section) in [a, b, c].into_iter().enumerate() {
        assert_eq!(index.get(section).unwrap().index(), expected);
    }
    assert!(index.get(InputSectionId::from_u32(1, 7)).is_none());
    assert!(index.get(InputSectionId::from_u32(2, 3)).is_none());
}
