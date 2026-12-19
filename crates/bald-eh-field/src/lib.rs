//! The kinds of `.eh_frame` relocation field a scan distinguishes.

/// What a relocation in `.eh_frame` does with its symbol, for
/// `bald_reloc_scan_loop::scan_eh_frame`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EhField {
    /// An imported absolute personality rewritten through its GOT slot.
    Indirect,
    /// An absolute address: a personality routine or LSDA pointer encoded
    /// `absptr`/`udata`/`sdata`, or a non-PIC object's `pc_begin`.
    Absolute,
    /// Relative to the field.
    PcRelative,
    /// Anything else (label-difference arithmetic, R_*_NONE): no symbol
    /// address the link has to provide.
    Other,
}
