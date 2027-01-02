//! Section and segment placement rules for the two ELF drivers.

use bald_elf_types::{PF_W, PF_X};

pub mod legacy;

/// Where a script's LOAD segments end besides ld's page and address rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SegmentRules {
    /// Code gets LOAD segments of its own (`-z separate-code`).
    pub separate_code: bool,
    /// Run as ld.lld: a segment also ends where a section's permissions are
    /// incompatible with its first section's.
    pub lld: Option<LldSegments>,
    /// `-N`/`-n` or neither, which segment rules are about pages at all.
    pub paging: Paging,
}

/// Whether the image is demand paged (`-N`/`-n` say not).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Paging {
    Demand,
    /// `-n`: GNU ld ends a segment only for a load-address break, a skipped
    /// page or loaded bytes after NOBITS ones; lld only for a load-address
    /// break or a permission change.
    NMagic,
    /// `-N`: as `-n`, but lld makes every section RWX, so permissions end
    /// no segment either.
    OMagic,
}

impl Paging {
    /// The paging `-n` (`nmagic`) and `-N` (`omagic`) ask for.
    pub fn of(nmagic: bool, omagic: bool) -> Self {
        match (nmagic, omagic) {
            (_, true) => Self::OMagic,
            (true, false) => Self::NMagic,
            (false, false) => Self::Demand,
        }
    }
}

impl SegmentRules {
    /// GNU ld's rules: no segment ends for permissions alone.
    pub fn gnu(separate_code: bool) -> Self {
        Self { separate_code, lld: None, paging: Paging::Demand }
    }
}

/// ld.lld's permission and RELRO rules for segments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LldSegments {
    pub xosegment: bool,
    /// `--rosegment` (the default): read-only data does not share code's
    /// segment. `--no-rosegment` lets a read-only section join an
    /// executable one, and the reverse.
    pub rosegment: bool,
    /// lld's `-z relro` for a script without `PHDRS`, as `Some(-z now)`: the
    /// RELRO sections (lld's `isRelroSection`, `.relro_padding` after a
    /// `DATA_SEGMENT_RELRO_END`) make the PT_GNU_RELRO, and the first section
    /// after them starts a LOAD.
    pub relro: Option<bool>,
}

impl LldSegments {
    /// The rule when run as ld.lld (`lld`), else none; `relro` as
    /// [`Self::relro`].
    pub fn when(lld: bool, rosegment: bool, relro: Option<bool>) -> Option<Self> {
        lld.then_some(Self { rosegment, relro, xosegment: true })
    }

    /// Without `--xosegment` (lld's default) execute-only sections join readable code.
    pub fn with_xosegment(self, xosegment: bool) -> Self {
        Self { xosegment, ..self }
    }
    /// Whether the next permissions require a new LOAD.
    pub fn breaks(self, lead: u32, next: u32) -> bool {
        let mut incompatible = lead ^ next;
        if next & PF_W == 0 && !self.rosegment && (!self.xosegment || lead != PF_X && next != PF_X) {
            incompatible &= !PF_X;
        }
        if next & PF_W == 0 && !self.xosegment {
            incompatible &= !bald_elf_types::PF_R;
        }
        incompatible != 0
    }
}
