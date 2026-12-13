//! A file's merge ordinals acquire link-wide positions during the serial fold.
use bald_input_types::{FileId, InputSectionId, SectionId};
use bald_layout_bin_chunks::FileMergeId;
use bald_layout_merge_types::MergeMapId;

/// Before the fold, keep the section indices in scan order. Afterwards the
/// parallel placement pass needs only the start of the reserved range.
pub struct FileMerges<'a>(State<'a>);

enum State<'a> {
    Pending(&'a [SectionId]),
    Assigned(Assigned),
}

#[derive(Clone, Copy)]
pub struct Assigned(usize);

const _: () = assert!(size_of::<FileMerges<'_>>() == size_of::<&[SectionId]>());

impl<'a> FileMerges<'a> {
    pub(crate) fn pending(sections: &'a [SectionId]) -> Self {
        Self(State::Pending(sections))
    }

    pub fn assign(&mut self, file: FileId, inputs: &mut Vec<InputSectionId>) {
        let State::Pending(sections) = self.0 else { panic!("file's merge slots already assigned") };
        let first = inputs.len();
        for &section in sections {
            inputs.push(InputSectionId::new(file, section));
        }
        self.0 = State::Assigned(Assigned(first));
    }

    pub fn assigned(&self) -> Option<Assigned> {
        match self.0 {
            State::Pending(_) => None,
            State::Assigned(base) => Some(base),
        }
    }
}

impl Assigned {
    /// The ELF input section bound covers every file's retained ordinals.
    #[inline]
    pub fn map(self, id: FileMergeId) -> MergeMapId {
        MergeMapId::from_usize_unchecked(self.0 + id.index())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_layout_bin_chunks::{PackedClass, SecClass};
    use bald_layout_placement::{DROPPED, Placement};

    #[test]
    fn only_the_fold_assigns_map_zero_and_discarded_inputs_do_not_spend_slots() {
        let kept = [SectionId::from_u32(2), SectionId::from_u32(7)];
        let mut files = [FileMerges::pending(&kept), FileMerges::pending(&[]), FileMerges::pending(&kept)];
        let mut inputs = Vec::new();
        for (fi, file) in files.iter_mut().enumerate() {
            assert!(file.assigned().is_none());
            file.assign(FileId::from_usize_unchecked(fi), &mut inputs);
        }
        assert_eq!(inputs.len(), 4);
        let ids = files.iter().map(|file| file.assigned().unwrap()).collect::<Vec<_>>();
        // The scatter can visit files and sections out of order.
        for (fi, local, expected) in [(2, 1, 3), (0, 0, 0), (2, 0, 2), (0, 1, 1)] {
            let packed = PackedClass::new(SecClass::Merge(FileMergeId::from_u32(local)));
            let SecClass::Merge(local) = packed.get() else { panic!() };
            let placement = Placement::merge(ids[fi].map(local));
            assert_eq!(placement.merge_map().index(), expected);
            assert_eq!(inputs[expected], InputSectionId::new(FileId::from_usize_unchecked(fi), kept[local.index()]));
        }
        let dropped = Placement { out_sec: DROPPED, offset: 0 };
        assert!(dropped.checked_merge_map().is_none());
    }
}
