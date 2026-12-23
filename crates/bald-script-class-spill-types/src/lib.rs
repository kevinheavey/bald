//! Section-class members that spilled, kept from one binning to the next.
#![forbid(clippy::pub_use)]
use bald_input_types::InputSectionId;
use bald_layout_merge_types::OutputSectionId;
use bald_script_sections::InputSpecId;

/// A section-class member that `ld.lld`'s spilling moved from the output
/// `source` to the class's next reference, `rank` in the output `target`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClassSpill {
    pub member: ClassMember,
    pub rank: InputSpecId,
    pub source: OutputSectionId,
    pub target: OutputSectionId,
}

/// The spills made so far, for the next binning of the same inputs.
#[derive(Clone, Debug, Default)]
pub struct ClassSpills {
    pub made: Vec<ClassSpill>,
    /// The binning has room for stubs. If that makes more members spill, the
    /// layout is a draft: stubs are planned again on where those went, so the
    /// room their old stubs still take is no reason to refuse the link.
    pub stubs: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ClassMember {
    Input(InputSectionId),
    /// A merged block, by its number.
    Merged(u32),
}
