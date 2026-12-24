//! Which program headers an image has besides its LOADs, and how many.

use bald_args_elf::Magic;

/// LLD drops the interpreter's header from an image without demand paging or without headers.
pub fn has_interp_header(lld: bool, magic: Magic, headerless: bool) -> bool {
    !(lld && (headerless || magic == Magic::NMagic))
}

pub fn has_phdr_header(interp: bool, lld: bool, magic: Magic, headerless: bool) -> bool {
    has_interp_header(lld, magic, headerless) && (interp || lld && magic == Magic::Normal && !headerless)
}

/// What asks for a program header besides the LOADs. Layout leaves room for as many before it
/// places the first section, and the writer refuses a table with another number of rows.
pub struct ExtraHeaders {
    /// Sections in the memory of a NUMA node.
    pub mbind: u64,
    /// Attributes for the machine.
    pub attributes: u64,
    pub notes: u64,
    /// Empty rows that a later link can fill.
    pub spare: u64,
    pub stack: bool,
    pub s390_pgste: bool,
    pub openbsd_nobtcfi: bool,
    pub openbsd_wxneeded: bool,
    pub tls: bool,
    pub eh_frame: bool,
    pub property: bool,
    pub sframe: bool,
    pub relro: bool,
    pub exidx: bool,
    pub dynamic: bool,
    pub interp: bool,
    pub phdr: bool,
}

impl ExtraHeaders {
    /// The number of rows, or `None` if it overflows.
    pub fn count(&self) -> Option<u64> {
        let fixed = self.mbind
            + self.attributes
            + self.notes
            + self.stack as u64
            + self.s390_pgste as u64
            + self.openbsd_nobtcfi as u64
            + self.openbsd_wxneeded as u64
            + self.tls as u64
            + self.eh_frame as u64
            + self.property as u64
            + self.sframe as u64
            + self.relro as u64
            + self.exidx as u64
            + self.dynamic as u64
            + self.interp as u64
            + self.phdr as u64;
        self.spare.checked_add(fixed)
    }
}
