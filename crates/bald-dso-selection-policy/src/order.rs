use bald_input_types::{DsoId, FileId};

#[derive(Clone, Copy)]
pub struct InputOrder<'a> {
    pub positional: bool,
    pub file_positions: &'a [usize],
    pub dso_positions: &'a [usize],
}

impl InputOrder<'_> {
    /// Both columns contain positions in the same link order. Missing
    /// ranks have different meanings for roots, history and DSO events.
    #[inline]
    pub fn file_position(self, file: FileId) -> Option<usize> {
        self.file_positions.get(file.index()).copied()
    }
    #[inline]
    pub fn dso_position(self, dso: DsoId) -> Option<usize> {
        self.dso_positions.get(dso.index()).copied()
    }
}
