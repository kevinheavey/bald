//! Positions in link order after archive and script ordering are settled.
#[derive(Clone, Copy, Default)]
#[repr(transparent)]
pub struct FileRanks<'a>(pub &'a [usize]);

#[derive(Clone, Copy, Default)]
#[repr(transparent)]
pub struct DsoRanks<'a>(pub &'a [usize]);

/// Columns share a coordinate system, but have different index domains.
/// Each consumer decides how to handle a missing rank.
///
/// ```compile_fail,E0308
/// use bald_layout_dyn_demand::ranks::{DsoRanks, FileRanks, InputRanks};
/// let files = FileRanks(&[0, 3]);
/// let dsos = DsoRanks(&[2, 1]);
/// let _ = InputRanks { files: dsos, dsos: files };
/// ```
#[derive(Clone, Copy, Default)]
pub struct InputRanks<'a> {
    pub files: FileRanks<'a>,
    pub dsos: DsoRanks<'a>,
}
