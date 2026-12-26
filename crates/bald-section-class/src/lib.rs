//! One byte of header facts per input section, for section walks that would
//! otherwise read each header (and often its name) only to skip it.

use bald_elf_abi::Shdr;

pub mod features;
pub mod names;

/// Header facts section walks filter on, one byte per section, so a walk
/// skips relocation and group sections without reading their headers.
#[repr(transparent)]
#[derive(Clone, Copy, Default)]
pub struct SectionClass(u8);

/// GNU ld collects dotted subsections into its unwind table. LLD treats
/// those as ordinary inputs, even when their contents are valid CFI.
#[inline]
pub fn is_eh_frame(name: &[u8], lld: bool) -> bool {
    name == b".eh_frame" || (!lld && name.starts_with(b".eh_frame."))
}

impl SectionClass {
    const ALLOC: u8 = 1;
    const COPIED: u8 = 2;
    const NAMED: u8 = 4;
    const MERGE: u8 = 8;
    const GC_NAMED: u8 = 16;
    const GC_PINNED: u8 = 32;
    const EH_FRAME: u8 = 64;
    const SFRAME: u8 = 128;

    #[inline]
    pub fn of(shdr: &Shdr) -> Self {
        use bald_elf_types::{
            SHF_ALLOC, SHF_MERGE, SHT_CREL, SHT_GROUP, SHT_LLVM_ADDRSIG, SHT_NOBITS, SHT_NULL, SHT_PROGBITS, SHT_REL,
            SHT_RELA, SHT_STRTAB, SHT_SYMTAB, SHT_SYMTAB_SHNDX,
        };
        let mut class = 0;
        if shdr.sh_flags & SHF_ALLOC != 0 {
            class |= Self::ALLOC;
        }
        if shdr.sh_flags & SHF_MERGE != 0 {
            class |= Self::MERGE;
        }
        // GNU ld and ld.lld keep an unloaded one too, and what it refers to.
        if shdr.sh_flags & (SHF_ALLOC | SHF_GNU_RETAIN) == SHF_GNU_RETAIN {
            class |= Self::GC_PINNED;
        }
        // Ordinary payload needs neither metadata classification nor note policy.
        if shdr.sh_type == SHT_PROGBITS {
            return Self(class | Self::COPIED | Self::NAMED);
        }
        let metadata =
            matches!(shdr.sh_type, SHT_NULL | SHT_SYMTAB | SHT_STRTAB | SHT_REL | SHT_RELA | SHT_CREL | SHT_GROUP)
                || matches!(shdr.sh_type, SHT_SYMTAB_SHNDX | SHT_LLVM_ADDRSIG);
        if !metadata && shdr.sh_type != SHT_NOBITS {
            class |= Self::COPIED;
        }
        if !metadata {
            class |= Self::NAMED;
        }
        if shdr.sh_type == bald_elf_types::SHT_NOTE {
            std::hint::cold_path();
            // Without GC_NAMED, GC_PINNED records an ungrouped note or a retained unloaded section.
            if shdr.sh_flags & bald_elf_types::SHF_GROUP == 0 {
                class |= Self::GC_PINNED;
            }
        }
        Self(class)
    }

    /// GNU stabs tables are payload. Only objects needing a rewritten view
    /// call this cold pass; ordinary section classification stays unchanged.
    #[cold]
    pub fn mark_stabstr(classes: &mut [Self], headers: &[Shdr], names: &[u8]) -> u64 {
        let mut bytes = 0u64;
        for (i, header) in headers.iter().enumerate() {
            if header.sh_type == bald_elf_types::SHT_STRTAB
                && names.get(header.sh_name as usize..).is_some_and(|name| name.starts_with(b".stabstr\0"))
                && let Some(class) = classes.get_mut(i)
            {
                class.0 |= Self::COPIED | Self::NAMED;
                bytes = bytes.saturating_add(header.sh_size);
            }
        }
        bytes
    }

    #[cfg(test)]
    /// GNU stabs strings are owned debug payload, unlike linker string tables.
    #[inline]
    fn for_input(shdr: &Shdr, names: &[u8]) -> Self {
        let mut class = Self::of(shdr);
        if stabs_strings(shdr, names) {
            class.0 |= Self::NAMED | Self::COPIED;
        }
        class
    }

    #[inline]
    pub fn alloc(self) -> bool {
        self.0 & Self::ALLOC != 0
    }

    /// A graph source: allocated data/code, an intrinsic note or a retained section. No new byte.
    #[inline]
    pub fn gc_source(self) -> bool {
        self.alloc() || self.0 & (Self::GC_NAMED | Self::GC_PINNED) == Self::GC_PINNED
    }

    /// Header capacity predicate; note roots are filtered per output driver.
    #[inline]
    pub fn gc_candidate(self, header: &Shdr) -> bool {
        self.alloc() || gc_source_header(header)
    }
    #[inline]
    pub fn gc_graph(self) -> bool {
        self.gc_source()
    }

    /// Contributes file bytes to an output: not NOBITS or linker metadata.
    #[inline]
    pub fn copied(self) -> bool {
        self.0 & Self::COPIED != 0
    }

    /// Not a symbol, string, relocation, group or addrsig table.
    #[inline]
    pub fn named(self) -> bool {
        self.0 & Self::NAMED != 0
    }

    #[inline]
    pub fn merge(self) -> bool {
        self.0 & Self::MERGE != 0
    }

    /// `with_gc_name` for an allocated section whose name the caller knows
    /// is neither GC-pinned nor `.eh_frame` or `.sframe`, nor the section
    /// flagged retained.
    #[inline]
    pub fn with_plain_gc_name(self) -> Self {
        debug_assert!(self.alloc());
        Self(self.0 | Self::GC_NAMED)
    }

    /// Record section GC's name facts for an allocated section or note root.
    #[inline]
    pub fn with_gc_name(self, name: &[u8], shdr: &Shdr) -> Self {
        self.with_gc_name_for(name, shdr, false)
    }

    #[inline]
    pub fn with_gc_name_for(self, name: &[u8], shdr: &Shdr, lld: bool) -> Self {
        if !self.alloc() && self.gc_source() {
            return self;
        }
        let mut class = self.0 | Self::GC_NAMED;
        if is_pinned(name, shdr) {
            class |= Self::GC_PINNED;
        }
        if is_eh_frame(name, lld) {
            class |= Self::EH_FRAME;
        }
        if name == b".sframe" {
            class |= Self::SFRAME;
        }
        Self(class)
    }

    /// (pinned, `.eh_frame`, `.sframe`) when the parse recorded them
    /// (`with_gc_name`).
    #[inline]
    pub fn gc_name(self) -> Option<(bool, bool, bool)> {
        (self.0 & Self::GC_NAMED != 0 || !self.alloc() && self.gc_source()).then_some((
            self.0 & Self::GC_PINNED != 0,
            self.0 & Self::EH_FRAME != 0,
            self.0 & Self::SFRAME != 0,
        ))
    }
}

pub const SHF_GNU_RETAIN: u64 = bald_elf_types::SHF_GNU_RETAIN;

/// Sections that are always roots (or must never be collected).
#[inline]
pub fn is_pinned(name: &[u8], shdr: &Shdr) -> bool {
    use bald_elf_types::{SHF_GROUP, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_NOTE, SHT_PREINIT_ARRAY};
    if shdr.sh_flags & SHF_GNU_RETAIN != 0 {
        return true;
    }
    // By type, whatever the name, as GNU ld (an ungrouped note) and ld.lld
    // (notes and the constructor arrays) keep them: `.mynote`, `.myinit`.
    match shdr.sh_type {
        SHT_NOTE if shdr.sh_flags & SHF_GROUP == 0 => return true,
        SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY => return true,
        _ => {}
    }
    if name.first() != Some(&b'.') {
        return unlinked_patchable_entries(name, shdr);
    }
    pinned_name(name)
}

/// `base`, or `base` with a suffix after a dot.
#[inline]
fn dotted(name: &[u8], base: &[u8]) -> bool {
    name == base || (name.starts_with(base) && name.get(base.len()) == Some(&b'.'))
}

/// Nearly every name fails this check (function-sections links ask it
/// for hundreds of thousands of .text.* / .rodata.* / .debug_* names),
/// so dispatch on the second byte: the common names fall out after one
/// or two byte compares instead of nine prefix scans.
#[inline]
fn pinned_name(name: &[u8]) -> bool {
    match name.get(1) {
        Some(b'i') => dotted(name, b".init") || dotted(name, b".init_array"),
        Some(b'f') => dotted(name, b".fini") || dotted(name, b".fini_array"),
        Some(b'p') => dotted(name, b".preinit_array"),
        Some(b'c') => name.starts_with(b".ctors"),
        Some(b'd') => name.starts_with(b".dtors"),
        Some(b'n') => false,
        Some(b't') => dotted(name, b".tm_clone_table"),
        Some(b's') => name == b".stapsdt.base",
        // GNU ld's KEEP (*(.jcr)); ld.lld keeps it too.
        Some(b'j') => name == b".jcr",
        _ => false,
    }
}

/// GCC 9's `__patchable_function_entries` without SHF_LINK_ORDER names no
/// function it belongs to, so GC cannot drop it with one: it is kept, with
/// a warning, rather than silently collected (GNU ld PR 25490).
#[inline]
pub fn unlinked_patchable_entries(name: &[u8], shdr: &Shdr) -> bool {
    shdr.sh_flags & bald_elf_types::SHF_LINK_ORDER == 0 && name == b"__patchable_function_entries"
}

/// Whether nothing but the section that it follows, or a reference, keeps a link-order section.
#[inline]
pub fn follows_owner(shdr: &Shdr) -> bool {
    shdr.sh_flags & (bald_elf_types::SHF_LINK_ORDER | SHF_GNU_RETAIN) == bald_elf_types::SHF_LINK_ORDER
}

/// A relocated terminator adds a pin for its frame table. GNU's default
/// script retains the table. A replacement script supplies its own KEEP
/// roots. Explicit flags and notes remain intrinsic in either case.
pub fn keeps_pin(name: &[u8], shdr: &Shdr, lld: bool, replacing: bool) -> bool {
    if !is_pinned(name, shdr) {
        let frame = is_eh_frame(name, lld);
        return !frame || (!lld && !replacing);
    }
    if replacing && !lld {
        return shdr.sh_flags & SHF_GNU_RETAIN != 0
            || unlinked_patchable_entries(name, shdr)
            || shdr.sh_type == bald_elf_types::SHT_NOTE
                && shdr.sh_flags & (bald_elf_types::SHF_GROUP | bald_elf_types::SHF_LINK_ORDER) == 0;
    }
    is_pinned_for(name, shdr, lld)
}

pub fn keeps_pin_with_script(name: &[u8], shdr: &Shdr, lld: bool, builtin: bool) -> bool {
    keeps_pin(name, shdr, lld, !builtin)
}

/// SystemTap/USDT probe notes (`<sys/sdt.h>`). Non-allocated, but they hold
/// the probed code's and `.stapsdt.base`'s addresses: GNU ld and gold keep
/// what any ungrouped note references, and so do the LLD personalities for
/// this note, or `--gc-sections` would silently zero the probe addresses.
pub const STAPSDT_NOTE: &[u8] = b".note.stapsdt";

/// Whether the LLD personalities treat a non-allocated pin candidate as a
/// GC root: the probe note and retained sections, checked once per candidate.
#[inline]
pub fn lld_non_alloc_root(name: &[u8], shdr: &Shdr) -> bool {
    shdr.sh_flags & SHF_GNU_RETAIN != 0 || shdr.sh_type == bald_elf_types::SHT_NOTE && name == STAPSDT_NOTE
}

/// The cached classifier is a driver-independent candidate set. Apply
/// the selected linker's KEEP rules only to those few candidates at marking.
pub fn is_pinned_for(name: &[u8], shdr: &Shdr, lld: bool) -> bool {
    if shdr.sh_flags & bald_elf_types::SHF_EXCLUDE != 0 {
        return false;
    }
    use bald_elf_types::{
        SHF_ALLOC, SHF_GROUP, SHF_LINK_ORDER, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_NOTE, SHT_PREINIT_ARRAY,
    };
    if shdr.sh_flags & SHF_GNU_RETAIN != 0
        || unlinked_patchable_entries(name, shdr)
        || (shdr.sh_type == SHT_NOTE
            && shdr.sh_flags & (SHF_GROUP | SHF_LINK_ORDER) == 0
            && (!lld || shdr.sh_flags & SHF_ALLOC != 0 || name == STAPSDT_NOTE))
        || (lld && matches!(shdr.sh_type, SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY))
    {
        return true;
    }
    keep_name(name, lld)
}

/// The names that the default script of either linker keeps. Intrinsic note
/// candidates that follow another section get here too, so dispatch once
/// instead of comparing every name.
#[inline]
fn keep_name(name: &[u8], lld: bool) -> bool {
    match name.get(1) {
        Some(b'i') => name == b".init" || dotted(name, b".init_array"),
        Some(b'f') => name == b".fini" || (!lld && dotted(name, b".fini_array")),
        Some(b'j') => name == b".jcr",
        Some(b'c') => name.starts_with(b".ctors") && (lld || dotted(name, b".ctors")),
        Some(b'd') => name.starts_with(b".dtors") && (lld || dotted(name, b".dtors")),
        Some(b'p') => !lld && name == b".preinit_array",
        _ => false,
    }
}

/// Whether the linker keeps a section that the GC scan pinned. `replacing` is a
/// script in place of GNU ld's own.
pub fn pin_is_root(name: &[u8], header: &Shdr, alloc: bool, lld: bool, replacing: bool, relocatable: bool) -> bool {
    if relocatable {
        return partial_pin_is_root(name, header, alloc, lld, replacing);
    }
    header.sh_flags & bald_elf_types::SHF_EXCLUDE == 0
        && (!lld || alloc || lld_non_alloc_root(name, header))
        && keeps_pin(name, header, lld, replacing)
}

/// As [`pin_is_root`], for `-r`.
fn partial_pin_is_root(name: &[u8], header: &Shdr, alloc: bool, lld: bool, replacing: bool) -> bool {
    if lld && !alloc && !lld_non_alloc_root(name, header) {
        return false;
    }
    if !lld && header.sh_flags & SHF_GNU_RETAIN == 0 && (dotted(name, b".ctors") || dotted(name, b".dtors")) {
        return false;
    }
    // Constructor arrays are intrinsic roots of partial links, even
    // when a GNU script replaces the default KEEP statements.
    if matches!(
        header.sh_type,
        bald_elf_types::SHT_INIT_ARRAY | bald_elf_types::SHT_FINI_ARRAY | bald_elf_types::SHT_PREINIT_ARRAY
    ) {
        return true;
    }
    let mut partial = *header;
    partial.sh_flags &= !bald_elf_types::SHF_EXCLUDE;
    keeps_pin(name, &partial, lld, replacing)
}

/// Header counterpart of the compact graph-source classifier.
#[inline]
pub fn gc_source_header(header: &Shdr) -> bool {
    header.sh_flags & (bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_LINK_ORDER | SHF_GNU_RETAIN) != 0
        || header.sh_type == bald_elf_types::SHT_NOTE && header.sh_flags & bald_elf_types::SHF_GROUP == 0
}

/// Unknown object-section types that require frontend policy checks.
#[inline]
pub fn unknown_input_type(kind: u32, flags: u64, lld: bool) -> bool {
    if kind < 0x6000_0000 {
        return !matches!(kind, 0..=4 | 7..=10 | 14..=18 | bald_elf_types::SHT_CREL)
            && (lld || !matches!(kind, 5 | 6 | 11 | 19));
    }
    // Both reference linkers copy a non-allocated section of the user range.
    let user = kind >= 0x8000_0000;
    if user { flags & bald_elf_types::SHF_ALLOC != 0 } else { !lld && kind >= 0x7000_0100 }
}

#[cfg(test)]
/// Exact-name exception to the structural SHT_STRTAB filter. Keep it on the
/// string-table arm so ordinary PROGBITS sections never read their name here.
#[inline]
fn stabs_strings(header: &Shdr, names: &[u8]) -> bool {
    header.sh_type == bald_elf_types::SHT_STRTAB
        && names.get(header.sh_name as usize..).is_some_and(|tail| tail.starts_with(b".stabstr\0"))
}

#[cfg(test)]
mod stabs_payload {
    use super::SectionClass;
    use bald_elf_abi::Shdr;
    use bald_elf_types::SHT_STRTAB;
    use bytemuck::Zeroable;

    #[test]
    fn only_object_owned_stabstr_is_payload() {
        // Kept in every personality, so `.stab` entries keep their names
        // (gold PR 10219).
        let header = Shdr { sh_type: SHT_STRTAB, sh_name: 1, ..Shdr::zeroed() };
        for (name, exact) in
            [(b"\0.stabstr\0".as_slice(), true), (b"\0.stabstr.extra\0", false), (b"\0.strtab\0", false)]
        {
            let class = SectionClass::for_input(&header, name);
            assert_eq!(class.named(), exact);
            assert_eq!(class.copied(), exact);
        }
    }
}
