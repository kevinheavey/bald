use bald_input_types::{DsoId, FileId};

#[derive(Clone, Copy)]
pub struct InputOrder<'a> {
    pub positional: bool,
    pub ranks: bald_layout_dyn_demand::ranks::InputRanks<'a>,
}

impl InputOrder<'_> {
    /// Both columns contain positions in the same link order. Missing
    /// ranks have different meanings for roots, history and DSO events.
    #[inline]
    pub fn file_position(self, file: FileId) -> Option<usize> {
        self.ranks.files.0.get(file.index()).copied()
    }
    #[inline]
    pub fn dso_position(self, dso: DsoId) -> Option<usize> {
        self.ranks.dsos.0.get(dso.index()).copied()
    }
}
