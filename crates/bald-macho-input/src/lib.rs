//! Mach-O objects carry a single anonymous `LC_SEGMENT_64` holding every
//! section; we flatten that into one section list.

use anyhow::{Context, Result, bail};
use bald_error::ResultExt as _;
use bald_error::implementation::{integer_context as int_context, integer_context_message as int_context_message};
use bald_error_core::ErrorKind;

use bald_macho_ids::{InputSectionId, SymbolId};
use bald_macho_read::{array_bounds, command_iter, is_macho, read_at, validate_string_table};
use bald_macho_types::{
    ARM_RELOC_PAIR, ARM64_RELOC_ADDEND, CPU_TYPE_ARM, CPU_TYPE_ARM64, DysymtabCommand, LC_DYSYMTAB,
    LC_LINKER_OPTIMIZATION_HINT, LC_LINKER_OPTION, LC_SEGMENT, LC_SEGMENT_64, LC_SYMTAB, LOH_ARM64_ADRP_ADD,
    LOH_ARM64_ADRP_ADD_LDR, LOH_ARM64_ADRP_ADD_STR, LOH_ARM64_ADRP_ADRP, LOH_ARM64_ADRP_LDR, LOH_ARM64_ADRP_LDR_GOT,
    LOH_ARM64_ADRP_LDR_GOT_LDR, LOH_ARM64_ADRP_LDR_GOT_STR, LinkeditDataCommand, MH_MAGIC, MH_OBJECT, N_ABS, N_INDR,
    N_PBUD, N_SECT, N_UNDF, Nlist, Nlist64, RelocationInfo, S_ATTR_PURE_INSTRUCTIONS, S_NON_LAZY_SYMBOL_POINTERS,
    S_THREAD_LOCAL_ZEROFILL, S_ZEROFILL, SECTION_TYPE, Section, Section64, SegmentCommand, SegmentCommand64,
    SymtabCommand,
};

use bald_macho_section_name::SectionName;
#[cfg(test)]
use bald_macho_types::MH_MAGIC_64;

pub mod archive;

use bald_macho_read::relocations::{relocation_write_width, validate_relocation_pair};

pub struct MachoSection {
    pub segname: SectionName,
    pub sectname: SectionName,
    /// Address assigned by the assembler within the object (used to resolve
    /// section-relative symbol values and local relocation targets).
    pub addr: u64,
    pub size: u64,
    /// File offset of the section's bytes (0 and no bytes for zerofill/bss).
    pub offset: u32,
    /// Alignment as a power-of-two exponent (e.g. 4 ⇒ 16-byte).
    pub align_pow2: u32,
    /// Atom offset within its original input section, for alignment congruence.
    pub alignment_offset: u64,
    pub flags: u32,
    /// Original section identity, preserved when this section splits into atoms.
    /// Atoms from one original section share an output segment and section name.
    pub input_section: InputSectionId,
    pub relocs: Vec<RelocationInfo>,
    /// Parallel to `relocs`: the second word of a scattered 32-bit ARM
    /// relocation (the target or subtrahend in-object address, per entry
    /// kind), or the subtrahend address a non-scattered PAIR carried in its
    /// own `r_address`. Zero for ordinary entries; empty means all zero.
    pub reloc_values: Vec<i32>,
    /// Bytes that REPLACE the object's own, when the linker has rewritten the
    /// section. `__eh_frame` pruning is the only user: dropping the FDEs of
    /// stripped functions changes the contents, not just which of them are
    /// used, so the section can no longer be a window onto the input file.
    pub rewritten: Option<Vec<u8>>,
}

#[cfg(target_pointer_width = "64")]
const _: [(); 144] = [(); std::mem::size_of::<MachoSection>()];

/// 32-bit ARM pair-lead relocation types: SECTDIFF, LOCAL_SECTDIFF, HALF
/// and HALF_SECTDIFF each pair with the PAIR entry that follows them.
const fn is_arm_pair_lead(rtype: u8) -> bool {
    matches!(rtype, 2 | 3 | 8 | 9) // SECTDIFF, LOCAL_SECTDIFF, HALF, HALF_SECTDIFF
}

#[derive(Clone, Copy, Debug)]
pub struct MachoLoh {
    pub kind: u8,
    pub args: [u64; 3],
}
impl MachoSection {
    /// The scattered second word for `relocs[index]`, or zero.
    #[inline]
    pub fn reloc_value(&self, index: usize) -> i32 {
        self.reloc_values.get(index).copied().unwrap_or(0)
    }

    /// Whether the section is in `segment`, by its segment name.
    #[inline]
    pub fn in_segment(&self, segment: bald_macho_types::Segment) -> bool {
        use bald_macho_types::Segment;
        // Fixed-width names compare in one step, without finding the
        // section name's length.
        const TEXT: SectionName = SectionName::literal("__TEXT");
        const LD: SectionName = SectionName::literal("__LD");
        const LLVM: SectionName = SectionName::literal("__LLVM");
        const DWARF: SectionName = SectionName::literal("__DWARF");
        self.segname
            == match segment {
                Segment::Text => TEXT,
                Segment::Ld => LD,
                Segment::Llvm => LLVM,
                Segment::Dwarf => DWARF,
                Segment::Other => return segment.is(&self.segname),
            }
    }
    /// Whether the section is a `kind` one, by its name.
    #[inline]
    pub fn is_section(&self, kind: bald_macho_types::SectionKind) -> bool {
        kind.is(&self.sectname)
    }
    /// Padding needed to preserve this atom's original alignment modulus.
    /// Input exponents have already been checked to be below 32.
    pub fn alignment_padding(&self, address: u64) -> u64 {
        let modulus =
            if self.sect_type() == bald_macho_types::S_CSTRING_LITERALS || self.flags & S_ATTR_PURE_INSTRUCTIONS != 0 {
                0
            } else {
                self.alignment_offset
            };
        modulus.wrapping_sub(address) & ((1u64 << self.align_pow2) - 1)
    }

    /// Legacy compilers mark DWARF frames coalesced; modern compilers use
    /// regular sections. Both describe the same frame stream.
    #[inline]
    pub fn compatible_type(&self, flags: u32) -> bool {
        let kind = flags & SECTION_TYPE;
        self.sect_type() == kind
            || (self.in_segment(bald_macho_types::Segment::Text)
                && self.is_section(bald_macho_types::SectionKind::EhFrame)
                && matches!(self.sect_type(), 0 | 0xb)
                && matches!(kind, 0 | 0xb))
    }
    pub fn sect_type(&self) -> u32 {
        self.flags & SECTION_TYPE
    }
    pub fn is_zerofill(&self) -> bool {
        matches!(self.sect_type(), S_ZEROFILL | S_THREAD_LOCAL_ZEROFILL)
    }
    pub fn is_code(&self) -> bool {
        self.flags & S_ATTR_PURE_INSTRUCTIONS != 0
    }
    /// `__DATA,__llvm_addrsig`, clang's `-faddrsig` table of the symbols
    /// whose addresses the program observes. It is for `--icf=safe`, not the
    /// image: a final link reads it and drops it, as ld64.lld does.
    pub fn is_addrsig(&self) -> bool {
        self.sectname == "__llvm_addrsig" && self.segname == "__DATA"
    }
}

pub struct MachoObject<'link> {
    /// Shared digests for copied inputs and verified predecessor pages.
    pub signature_reuse: Option<std::sync::Arc<bald_macho_sign_reuse::Reuse>>,
    pub copy_hashes: Option<&'link bald_input_copy_hash::Plans<'link>>,
    pub name: String,
    /// The object's bytes, borrowed from this link's input storage (a
    /// mapping, an arena, or a subslice of an archive's mapping) so parsing
    /// copies nothing.
    pub data: &'link [u8],
    pub cputype: i32,
    /// Distinguishes arm64e from plain arm64, which changes the pointer
    /// format the image must use.
    pub cpusubtype: i32,
    /// mach_header_64.flags. `MH_SUBSECTIONS_VIA_SYMBOLS` is the one that
    /// matters: it is the compiler's promise that every symbol in a section
    /// starts an independently-relocatable subsection, which is what makes
    /// splitting `__text` into per-function atoms legal.
    pub flags: u32,
    /// Original file ordinal for section placement when lazy read order differs.
    /// Zero uses the ordinary object-vector order.
    pub layout_order: u32,
    /// Apple platform, or zero for objects without a version command. This
    /// uses existing byte padding rather than widening per-object state.
    pub platform: u8,
    /// Cached from the version command while it is parsed.
    minimum_os: u32,
    /// Computed during symbol validation; occupies existing per-object padding.
    pub has_weak_definitions: bool,
    /// Generated in this link, rather than an original native definition.
    pub lto_generated: bool,
    /// Native weak copies preempted by earlier IR; retain their atoms for local references.
    pub lto_weak_losers: Option<Box<Vec<usize>>>,
    pub sections: Vec<MachoSection>,
    pub symbols: Vec<Nlist64>,
    /// Allows ordinary links to skip the object-alias scan entirely.
    pub has_indirect_symbols: bool,
    sym_name_lens: Vec<u32>,
    /// Computed with name lengths during parsing, reused before input symbol
    /// names are rewritten. Parallel to the original symbol table.
    sym_name_hashes: Vec<u64>,
    /// Arguments from this object's `LC_LINKER_OPTION` commands, one Vec per
    /// command (`["-lswiftCore"]`, or `["-framework", "IOKit"]`).
    ///
    /// Swift depends on these: `swiftc` names only `-lswiftCore` on the link
    /// line and expects the linker to pull the rest from the objects.
    pub linker_options: Vec<Vec<String>>,
    /// ARM64 linker optimization hints. Arguments are instruction addresses
    /// in the object's section-address space.
    pub optimization_hints: Vec<MachoLoh>,
    /// Where this object's `LC_DATA_IN_CODE` entries are in `data`, and
    /// how many; see `data_in_code`.
    data_in_code: (u32, u32),
    /// Which section each symbol is defined in, 0-based, parallel to
    /// `symbols`. Meaningful only where `is_defined_sect()`.
    ///
    /// Use this, not `n_sect`: that is a BYTE, and splitting `__text` into
    /// atoms routinely gives an object more than 255 sections.
    pub sym_sect: Vec<InputSectionId>,
    /// Symbol string table (the LC_SYMTAB stroff blob).
    pub strtab_off: usize,
    pub strtab_len: usize,
}

impl<'link> MachoObject<'link> {
    #[inline]
    pub fn is_lto_weak_loser(&self, symbol: usize) -> bool {
        self.lto_weak_losers.as_ref().is_some_and(|rows| rows.binary_search(&symbol).is_ok())
    }

    /// A source-local label preceding a preempted weak name owns the same atom independently.
    pub fn is_lto_weak_anchor(&self, index: usize) -> bool {
        self.lto_weak_losers.as_ref().is_some_and(|rows| {
            rows.iter().any(|&loser| {
                index < loser
                    && self.sym_sect[index] == self.sym_sect[loser]
                    && self.symbols[index].n_value == self.symbols[loser].n_value
            })
        })
    }

    /// Every symbol's name and `sym_name_hashed` hash, in symbol order,
    /// borrowed from the input rather than the object so they outlive a
    /// later mutable borrow of it.
    pub fn symbol_names(&self) -> Vec<(&'link [u8], u64)> {
        let data: &'link [u8] = self.data;
        (self.symbols.iter().enumerate())
            .map(|(index, symbol)| {
                let name = self.sym_name_in(data, symbol);
                let hash =
                    (self.sym_name_hashes.get(index).copied()).unwrap_or_else(|| bald_name_table::hash_bytes(name));
                (name, hash)
            })
            .collect()
    }
}

impl<'link> MachoObject<'link> {
    /// Legacy x86 objects may spell a simulator's device platform. That
    /// compatibility is within one OS family, never across Apple OSes.
    pub fn validate_platform(&self, expected: u32) -> Result<()> {
        let found = u32::from(self.platform);
        if found == 0 || expected == 0 || found == expected || bald_macho_read::supports_platform(self.data, expected)?
        {
            return Ok(());
        }
        bail!("{}: object platform {found} differs from target platform {expected}", self.name)
    }

    /// Ordinary objects use their cached version; zippered objects may name another target.
    pub fn minimum_os(&self, expected: u32) -> Result<u32> {
        if u32::from(self.platform) == expected {
            return Ok(self.minimum_os);
        }
        let header = bald_macho_read::read_header(self.data)?;
        for (_, command, bytes) in command_iter(self.data, &header)? {
            if command.cmd == bald_macho_types::LC_BUILD_VERSION && read_at::<u32>(bytes, 8, "platform")? == expected {
                return read_at(bytes, 12, "minimum deployment version");
            }
        }
        Ok(0)
    }

    /// Its `(platform, minimum, sdk)` from its version command, if it has
    /// one: what ld64 targets when no `-platform_version` is given.
    pub fn build_version(&self) -> Option<(u32, u32, u32)> {
        if self.platform == 0 {
            return None;
        }
        let header = bald_macho_read::read_header(self.data).ok()?;
        let sdk = (command_iter(self.data, &header).ok()?).find_map(|(_, command, bytes)| match command.cmd {
            bald_macho_types::LC_BUILD_VERSION => read_at::<u32>(bytes, 16, "SDK version").ok(),
            0x24 | 0x25 | 0x2f | 0x30 => read_at::<u32>(bytes, 12, "SDK version").ok(),
            _ => None,
        });
        Some((u32::from(self.platform), self.minimum_os, sdk.unwrap_or(self.minimum_os)))
    }

    /// An explicit target can link only dylibs or synthetic sections.
    pub fn empty(cputype: i32) -> Self {
        const HEADER: &[u8] = b"\xcf\xfa\xed\xfe\x0c\0\0\x01\0\0\0\0\x01\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0";
        const HEADER_32: &[u8] = b"\xce\xfa\xed\xfe\x0c\0\0\0\0\0\0\0\x01\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0";
        let mut object =
            parse_bytes("<linker>".into(), if cputype == bald_macho_types::CPU_TYPE_ARM { HEADER_32 } else { HEADER })
                .expect("valid empty Mach-O object");
        object.cputype = cputype;
        object.cpusubtype = match cputype {
            bald_macho_types::CPU_TYPE_X86_64 => bald_macho_types::CPU_SUBTYPE_X86_64_ALL,
            bald_macho_types::CPU_TYPE_ARM => bald_macho_types::CPU_SUBTYPE_ARM_V7,
            _ => 0,
        };
        object.sections.push(MachoSection {
            segname: SectionName::literal("__TEXT"),
            sectname: SectionName::literal("__text"),
            addr: 0,
            size: 0,
            offset: 0,
            align_pow2: 0,
            flags: S_ATTR_PURE_INSTRUCTIONS,
            alignment_offset: 0,
            input_section: InputSectionId::from_u32(1),
            relocs: Vec::new(),
            reloc_values: Vec::new(),
            rewritten: None,
        });
        object
    }

    /// The validated string-table target of an N_INDR symbol.
    pub fn indirect_target(&self, symbol: &Nlist64) -> &[u8] {
        let rest = &self.data[self.strtab_off + symbol.n_value as usize..self.strtab_off + self.strtab_len];
        &rest[..memchr::memchr(0, rest).unwrap()]
    }
    /// `LC_DATA_IN_CODE` entries: (address in the object's section-address
    /// space, length, kind).
    pub fn data_in_code(&self) -> impl Iterator<Item = (u32, u16, u16)> + '_ {
        let (start, count) = (self.data_in_code.0 as usize, self.data_in_code.1 as usize);
        (self.data[start..start + count * 8].as_chunks::<8>().0.iter()).map(|entry| {
            (
                u32::from_le_bytes(entry[..4].try_into().expect("four bytes")),
                u16::from_le_bytes(entry[4..6].try_into().expect("two bytes")),
                u16::from_le_bytes(entry[6..].try_into().expect("two bytes")),
            )
        })
    }

    /// `sym`'s index in the parsed symbol table, if it is one of its records.
    /// Copied or appended records have no cached name length or hash.
    fn parsed_index(&self, sym: &Nlist64) -> Option<usize> {
        let width = std::mem::size_of::<Nlist64>();
        let offset = (sym as *const Nlist64 as usize).wrapping_sub(self.symbols.as_ptr() as usize);
        offset.is_multiple_of(width).then_some(offset / width)
    }

    /// The `sym_name_hashed` hash of the symbol at `index`, without
    /// reading its name when the parse kept the hash.
    #[inline]
    pub fn symbol_hash(&self, index: usize) -> u64 {
        match self.sym_name_hashes.get(index) {
            Some(&hash) => hash,
            None => bald_name_table::hash_bytes(self.sym_name(&self.symbols[index])),
        }
    }

    pub fn sym_name_hashed(&self, sym: &Nlist64) -> (&[u8], u64) {
        let bytes = self.sym_name(sym);
        let hash = (self.parsed_index(sym))
            .and_then(|index| self.sym_name_hashes.get(index).copied())
            .unwrap_or_else(|| bald_name_table::hash_bytes(bytes));
        (bytes, hash)
    }

    pub fn sym_name(&self, sym: &Nlist64) -> &'link [u8] {
        self.sym_name_in(self.data, sym)
    }

    /// `sym_name`, borrowed from `data`, which must be this object's input.
    fn sym_name_in<'data>(&self, data: &'data [u8], sym: &Nlist64) -> &'data [u8] {
        let base = self.strtab_off + sym.n_strx as usize;
        if sym.n_strx == 0 || base >= self.strtab_off + self.strtab_len {
            return b"";
        }
        let rest = &data[base..self.strtab_off + self.strtab_len];
        let end = (self.parsed_index(sym))
            .and_then(|index| self.sym_name_lens.get(index))
            .map(|&len| len as usize)
            .unwrap_or_else(|| memchr::memchr(0, rest).unwrap_or(rest.len()));
        &rest[..end]
    }

    /// The external symbol defined at `address` in `section`: what a
    /// section-based relocation names when the assembler resolved a
    /// reference to a global defined in the same object, as it does for a
    /// compact-unwind record's personality.
    fn external_symbol_at(&self, section: InputSectionId, address: u64) -> Option<SymbolId> {
        (self.symbols.iter().zip(&self.sym_sect))
            .position(|(symbol, &symbol_section)| {
                symbol.is_ext()
                    && symbol.is_defined_sect()
                    && !symbol.is_stab()
                    && symbol_section == section
                    && symbol.n_value == address
            })
            .map(SymbolId::from_usize_unchecked)
    }

    /// The symbol a pointer relocation in `bytes`, its section's contents,
    /// names: its own for an extern relocation, else a defined symbol at
    /// the in-object address the field holds.
    pub fn pointer_symbol(&self, bytes: &[u8], r: &RelocationInfo) -> Option<SymbolId> {
        if r.is_extern() {
            return Some(SymbolId::from_raw(r.symbolnum()));
        }
        let section = InputSectionId::from_macho_ordinal(r.symbolnum())?;
        let at = usize::try_from(r.r_address).ok()?;
        let address = match r.field_width() {
            8 => u64::from_le_bytes(bytes.get(at..at.checked_add(8)?)?.try_into().ok()?),
            4 => u64::from(u32::from_le_bytes(bytes.get(at..at.checked_add(4)?)?.try_into().ok()?)),
            _ => return None,
        };
        self.external_symbol_at(section, address).or_else(|| {
            self.symbols
                .iter()
                .enumerate()
                .find(|&(index, symbol)| {
                    !symbol.is_stab()
                        && symbol.is_defined_sect()
                        && self.sym_sect[index] == section
                        && symbol.n_value == address
                })
                .map(|(index, _)| SymbolId::from_usize_unchecked(index))
        })
    }

    /// Raw bytes of a section (empty for zerofill).
    pub fn section_bytes<'a>(&'a self, sec: &'a MachoSection) -> &'a [u8] {
        if let Some(b) = &sec.rewritten {
            return b;
        }
        if sec.is_zerofill() || sec.size == 0 {
            return &[];
        }
        let start = sec.offset as usize;
        // Parsing rejected non-zerofill sections whose size does not fit the
        // host or whose complete byte range lies outside the input.
        let size = sec.size as usize;
        debug_assert_eq!(size as u64, sec.size);
        &self.data[start..start + size]
    }
}

// No `parse(path)`: mapping policy and ownership of the bytes belong to the
// driver; this crate only turns bytes into a MachoObject.

pub fn parse_bytes(name: String, data: &[u8]) -> bald_error_core::Result<MachoObject<'_>> {
    parse_bytes_impl(name, data).with_kind(ErrorKind::InvalidInput)
}

fn parse_bytes_impl(name: String, data: &[u8]) -> Result<MachoObject<'_>> {
    if !is_macho(data) || data.len() < 28 {
        bail!("{name}: not a Mach-O object");
    }
    let hdr = bald_macho_read::read_header(data)?;
    let is32 = hdr.magic == MH_MAGIC;
    if hdr.filetype != MH_OBJECT {
        bail!("{name}: not a Mach-O relocatable object (filetype {})", hdr.filetype);
    }

    let mut sections: Vec<MachoSection> = Vec::new();
    let mut linker_options: Vec<Vec<String>> = Vec::new();
    let mut optimization_hints: Vec<MachoLoh> = Vec::new();
    let mut data_in_code = (0u32, 0u32);
    let mut symbols: Vec<Nlist64> = Vec::new();
    let mut strtab_off = 0usize;
    let mut strtab_len = 0usize;
    let mut has_symtab = false;
    let mut platform = 0;
    let mut minimum_os = 0;
    // Per-section `reserved1`: the indirect-symbol table index for the
    // pointer sections a 32-bit object binds through `__nl_symbol_ptr`.
    let mut sect_reserved1: Vec<u32> = Vec::new();
    let mut indirect_table: Option<(u32, u32)> = None;

    let commands = command_iter(data, &hdr)?;
    for (off, lc, command) in commands {
        let cmdsize = command.len();
        match lc.cmd {
            bald_macho_types::LC_BUILD_VERSION => {
                let version: bald_macho_types::BuildVersionCommand = read_at(command, 0, "LC_BUILD_VERSION")?;
                platform =
                    u8::try_from(version.platform).map_err(|e| int_context(e, "unrecognized Mach-O platform"))?;
                minimum_os = version.minos;
            }
            0x24 | 0x25 | 0x2f | 0x30 => {
                let _: u32 = read_at(command, 12, "LC_VERSION_MIN SDK")?;
                minimum_os = read_at(command, 8, "LC_VERSION_MIN version")?;
                let simulator = hdr.cputype == bald_macho_types::CPU_TYPE_X86_64;
                platform = match (lc.cmd, simulator) {
                    (0x24, _) => 1,
                    (0x25, false) => 2,
                    (0x25, true) => 7,
                    (0x2f, false) => 3,
                    (0x2f, true) => 8,
                    (0x30, false) => 4,
                    (0x30, true) => 9,
                    _ => unreachable!(),
                };
            }
            LC_SEGMENT_64 | LC_SEGMENT if (lc.cmd == LC_SEGMENT_64) != is32 => {
                // One section list per object in practice; 32-bit segment
                // and section records are the u32 forms of the 64-bit ones.
                struct RawSection {
                    segname: [u8; 16],
                    sectname: [u8; 16],
                    addr: u64,
                    size: u64,
                    offset: u32,
                    align: u32,
                    reloff: u32,
                    nreloc: u32,
                    flags: u32,
                    reserved1: u32,
                }
                let (seg_hdr, stride, nsects) = if is32 {
                    let seg: SegmentCommand = read_at(command, 0, "LC_SEGMENT")?;
                    (56usize, 68usize, seg.nsects as usize)
                } else {
                    let seg: SegmentCommand64 = read_at(command, 0, "LC_SEGMENT_64")?;
                    (72usize, 80usize, seg.nsects as usize)
                };
                let Some(sect_bytes) = nsects.checked_mul(stride) else {
                    bail!("{name}: section headers overflow");
                };
                array_bounds::<1>(command, seg_hdr, sect_bytes, "section headers")?;
                let mut so = off + seg_hdr;
                for _ in 0..nsects {
                    let sc: RawSection = if is32 {
                        let s: Section = read_at(command, so - off, "Mach-O section header")?;
                        RawSection {
                            segname: s.segname,
                            sectname: s.sectname,
                            addr: u64::from(s.addr),
                            size: u64::from(s.size),
                            offset: s.offset,
                            align: s.align,
                            reloff: s.reloff,
                            nreloc: s.nreloc,
                            flags: s.flags,
                            reserved1: s.reserved1,
                        }
                    } else {
                        let s: Section64 = read_at(command, so - off, "Mach-O section header")?;
                        RawSection {
                            segname: s.segname,
                            sectname: s.sectname,
                            addr: s.addr,
                            size: s.size,
                            offset: s.offset,
                            align: s.align,
                            reloff: s.reloff,
                            nreloc: s.nreloc,
                            flags: s.flags,
                            reserved1: s.reserved1,
                        }
                    };
                    let nreloc = sc.nreloc as usize;
                    let ro = sc.reloff as usize;
                    array_bounds::<8>(data, ro, nreloc, "relocations")?;
                    let mut relocs = Vec::with_capacity(nreloc);
                    for k in 0..nreloc {
                        relocs.push(read_at::<RelocationInfo>(data, ro + k * 8, "relocation")?);
                    }
                    // 32-bit ARM scattered words pack type/length/pcrel and a
                    // 24-bit address in the first word and the pair value in
                    // the second; normalize them into ordinary entries and
                    // park the second word in `reloc_values`. A PAIR then
                    // takes its lead's site as its own address (its filed
                    // address is either garbage or the subtrahend, which the
                    // non-scattered form keeps in `reloc_values` instead).
                    let mut reloc_values: Vec<i32> = Vec::new();
                    if is32 && !relocs.is_empty() {
                        let mut scattered = vec![false; relocs.len()];
                        reloc_values = vec![0; relocs.len()];
                        for (index, r) in relocs.iter_mut().enumerate() {
                            if r.r_address < 0 {
                                let word1 = r.r_address as u32;
                                let rtype = ((word1 >> 24) & 0xf) as u8;
                                if rtype >= 10 || rtype == 4 {
                                    bail!("{name}: unsupported scattered relocation type {rtype} at index {index}");
                                }
                                reloc_values[index] = r.r_info as i32;
                                scattered[index] = true;
                                r.r_info = (u32::from(rtype) << 28)
                                    | (((word1 >> 28) & 0x3) << 25)
                                    | (((word1 >> 30) & 0x1) << 24);
                                r.r_address = (word1 & 0x00ff_ffff) as i32;
                                // Every scattered entry carries the marker, so
                                // it stays distinct from an ordinary R_ABS
                                // relocation (symbol field 0) whose addend is
                                // the field content rather than reloc_values.
                                r.r_info |= bald_macho_types::ARM_NORMALIZED_SCATTERED;
                                if rtype == ARM_RELOC_PAIR {
                                    // A HALF pair uses these bits for the other immediate half.
                                    r.r_info |= word1 & 0xffff;
                                }
                            }
                        }
                        for index in 1..relocs.len() {
                            if relocs[index].r_type() == ARM_RELOC_PAIR && is_arm_pair_lead(relocs[index - 1].r_type())
                            {
                                if !scattered[index] {
                                    reloc_values[index] = relocs[index].r_address;
                                    // The ordinary PAIR symbol field is reserved; LLVM writes 0xffffff.
                                    relocs[index].r_info &= 0xff00_0000;
                                }
                                relocs[index].r_address = relocs[index - 1].r_address;
                            }
                        }
                    }
                    // A non-zerofill section's bytes must lie within the file so
                    // section_bytes() can slice them without a bounds check.
                    let zerofill = matches!(sc.flags & SECTION_TYPE, S_ZEROFILL | S_THREAD_LOCAL_ZEROFILL);
                    if !zerofill && sc.size != 0 {
                        let size = usize::try_from(sc.size).map_err(|conversion_error| {
                            int_context_message(conversion_error, format!("{name}: section size exceeds memory"))
                        })?;
                        let end = array_bounds::<1>(data, sc.offset as usize, size, "section data")?;
                        if sc.flags & SECTION_TYPE == bald_macho_types::S_CSTRING_LITERALS && data[end - 1] != 0 {
                            bail!("{name}: C string section is not null terminated");
                        }
                    }
                    let segname = SectionName::from_field(&sc.segname)
                        .with_context(|| format!("{name}: section has a non-UTF-8 segment name"))?;
                    let sectname = SectionName::from_field(&sc.sectname)
                        .with_context(|| format!("{name}: section has a non-UTF-8 section name"))?;
                    // `aligned(1 << 20)` is real; past 2^31 is not, and as
                    // ld64.lld does, it is refused rather than clamped.
                    if sc.align >= 32 {
                        bail!("{name}: alignment {} of section {segname},{sectname} is too large", sc.align);
                    }
                    sect_reserved1.push(sc.reserved1);
                    sections.push(MachoSection {
                        segname,
                        sectname,
                        addr: sc.addr,
                        size: sc.size,
                        offset: sc.offset,
                        // ld64 aligns each 4/8/16-byte literal naturally
                        // whatever the header says (`alignmentForAtom`).
                        align_pow2: match sc.flags & SECTION_TYPE {
                            bald_macho_types::S_4BYTE_LITERALS => sc.align.max(2),
                            bald_macho_types::S_8BYTE_LITERALS => sc.align.max(3),
                            bald_macho_types::S_16BYTE_LITERALS => sc.align.max(4),
                            _ => sc.align,
                        },
                        flags: sc.flags,
                        alignment_offset: 0,
                        input_section: InputSectionId::from_u32(
                            u32::try_from(sections.len()).map_err(|e| int_context(e, "too many Mach-O sections"))?,
                        ),
                        relocs,
                        reloc_values,
                        rewritten: None,
                    });
                    so += stride;
                }
            }
            LC_LINKER_OPTION => {
                // count, then that many NUL-terminated strings, padded to
                // cmdsize. Bounds come from cmdsize, which was checked above.
                let n = read_at::<u32>(command, 8, "LC_LINKER_OPTION count")? as usize;
                if n > 64 {
                    bail!("{name}: LC_LINKER_OPTION contains too many arguments ({n})");
                }
                let mut p = off + 12;
                let end = off + cmdsize;
                let mut args = Vec::with_capacity(n.min(16));
                for _ in 0..n {
                    if p >= end {
                        bail!("{name}: truncated LC_LINKER_OPTION arguments");
                    }
                    let rest = &data[p..end];
                    let len = rest
                        .iter()
                        .position(|&byte| byte == 0)
                        .with_context(|| format!("{name}: unterminated LC_LINKER_OPTION argument"))?;
                    args.push(
                        std::str::from_utf8(&rest[..len])
                            .with_context(|| format!("{name}: LC_LINKER_OPTION argument is not UTF-8"))?
                            .to_owned(),
                    );
                    p += len + 1;
                }
                if !args.is_empty() {
                    linker_options.push(args);
                }
            }
            LC_LINKER_OPTIMIZATION_HINT => {
                let command: LinkeditDataCommand = read_at(command, 0, "LC_LINKER_OPTIMIZATION_HINT")?;
                let start = command.dataoff as usize;
                let end = array_bounds::<1>(data, start, command.datasize as usize, "linker optimization hints")?;
                let mut pos = start;
                let read_uleb = |pos: &mut usize| -> Result<u64> {
                    use bald_binary_read::leb128::Leb128Error;

                    bald_binary_read::leb128::read_uleb128(&data[..end], pos).map_err(|error| {
                        match error {
                            Leb128Error::Truncated => {
                                anyhow::anyhow!("truncated ULEB in linker optimization hints")
                            }
                            // Running into the command's end is truncation.
                            Leb128Error::TooLong if *pos == end => {
                                anyhow::anyhow!("truncated ULEB in linker optimization hints")
                            }
                            Leb128Error::Overflow | Leb128Error::TooLong => {
                                anyhow::anyhow!("overflowing ULEB in linker optimization hints")
                            }
                        }
                    })
                };
                while pos < end {
                    let kind = read_uleb(&mut pos)?;
                    if kind == 0 {
                        break;
                    }
                    let count = read_uleb(&mut pos)?;
                    if count > 64 {
                        bail!("too many arguments in linker optimization hint");
                    }
                    let count = count as usize;
                    let mut args = [0u64; 3];
                    for index in 0..count {
                        let value = read_uleb(&mut pos)?;
                        if index < args.len() {
                            args[index] = value;
                        }
                    }
                    let Ok(kind) = u8::try_from(kind) else {
                        continue;
                    };
                    let expected = match kind {
                        LOH_ARM64_ADRP_ADRP | LOH_ARM64_ADRP_LDR | LOH_ARM64_ADRP_ADD | LOH_ARM64_ADRP_LDR_GOT => 2,
                        LOH_ARM64_ADRP_ADD_LDR
                        | LOH_ARM64_ADRP_LDR_GOT_LDR
                        | LOH_ARM64_ADRP_ADD_STR
                        | LOH_ARM64_ADRP_LDR_GOT_STR => 3,
                        _ => 0,
                    };
                    if expected != 0 && count == expected {
                        optimization_hints.push(MachoLoh { kind, args });
                    }
                }
            }
            bald_macho_types::LC_DATA_IN_CODE => {
                let start = read_at::<u32>(command, 8, "LC_DATA_IN_CODE offset")? as usize;
                let size = read_at::<u32>(command, 12, "LC_DATA_IN_CODE size")? as usize;
                if !size.is_multiple_of(8) {
                    bail!("{name}: partial data-in-code entry");
                }
                array_bounds::<8>(data, start, size / 8, "data-in-code entries")?;
                data_in_code = (start as u32, (size / 8) as u32);
            }
            LC_DYSYMTAB => {
                let ds: DysymtabCommand = read_at(command, 0, "LC_DYSYMTAB")?;
                indirect_table = Some((ds.indirectsymoff, ds.nindirectsyms));
            }
            LC_SYMTAB => {
                let st: SymtabCommand = read_at(command, 0, "LC_SYMTAB")?;
                let nsyms = st.nsyms as usize;
                let sy = st.symoff as usize;
                if is32 {
                    array_bounds::<12>(data, sy, nsyms, "symbol table")?;
                    symbols.reserve(nsyms);
                    for k in 0..nsyms {
                        symbols.push(Nlist64::from(&read_at::<Nlist>(data, sy + k * 12, "symbol")?));
                    }
                } else {
                    array_bounds::<16>(data, sy, nsyms, "symbol table")?;
                    symbols.reserve(nsyms);
                    for k in 0..nsyms {
                        symbols.push(read_at::<Nlist64>(data, sy + k * 16, "symbol")?);
                    }
                }
                strtab_off = st.stroff as usize;
                strtab_len = st.strsize as usize;
                // The string table must lie within the file; sym_name indexes it.
                array_bounds::<1>(data, strtab_off, strtab_len, "string table")?;
                has_symtab = true;
            }
            _ => {}
        }
    }

    // A 32-bit object's `__nl_symbol_ptr` slots are bound through the
    // LC_DYSYMTAB indirect table (section `reserved1` is the first slot's
    // index), with no relocation of their own. Synthesize the VANILLA
    // relocs the rest of the pipeline expects, skipping slots an explicit
    // relocation already covers.
    if is32 && sections.iter().any(|sec| sec.size != 0 && sec.flags & SECTION_TYPE == S_NON_LAZY_SYMBOL_POINTERS) {
        let (indirect_off, indirect_count) =
            indirect_table.with_context(|| format!("{name}: pointer section without LC_DYSYMTAB indirect symbols"))?;
        array_bounds::<4>(data, indirect_off as usize, indirect_count as usize, "indirect symbols")?;
        let ranges: Vec<_> = sections.iter().map(|sec| (sec.addr, sec.size)).collect();
        for (si, sec) in sections.iter_mut().enumerate() {
            if sec.size == 0 || sec.flags & SECTION_TYPE != S_NON_LAZY_SYMBOL_POINTERS {
                continue;
            }
            if !sec.size.is_multiple_of(4) {
                bail!("{name}: pointer section {} is not a whole number of 4-byte slots", sec.sectname);
            }
            let first = sect_reserved1[si] as usize;
            let mut explicit: Vec<_> = sec.relocs.iter().map(|r| r.r_address).collect();
            explicit.sort_unstable();
            sec.reloc_values.resize(sec.relocs.len(), 0);
            for slot in 0..(sec.size / 4) as usize {
                let offset = i32::try_from(slot * 4).context("indirect pointer offset exceeds 2 GiB")?;
                if explicit.binary_search(&offset).is_ok() {
                    continue;
                }
                let index = first.checked_add(slot).context("indirect symbol index overflows")?;
                if index >= indirect_count as usize {
                    bail!("{name}: indirect symbol index {index} out of range");
                }
                let symbolnum = read_at::<u32>(data, indirect_off as usize + index * 4, "indirect symbol")?;
                let info = if symbolnum & 0x4000_0000 != 0 {
                    continue;
                } else if symbolnum & 0x8000_0000 != 0 {
                    let value: u32 = read_at(data, sec.offset as usize + slot * 4, "indirect pointer")?;
                    let ordinal = ranges
                        .iter()
                        .position(|&(start, size)| {
                            u64::from(value) >= start && u64::from(value) < start.saturating_add(size)
                        })
                        .with_context(|| {
                            format!("{name}: local indirect pointer {value:#x} is outside its sections")
                        })?
                        + 1;
                    (2 << 25) | u32::try_from(ordinal)?
                } else {
                    if symbolnum as usize >= symbols.len() || symbolnum > 0x00ff_ffff {
                        bail!("{name}: indirect symbol {symbolnum} out of range");
                    }
                    (2 << 25) | (1 << 27) | symbolnum
                };
                sec.relocs.push(RelocationInfo { r_address: offset, r_info: info });
                sec.reloc_values.push(0);
            }
        }
    }

    // Relocations are validated here, once both the symbol and section tables
    // are known (their load commands can appear in either order): an extern
    // relocation's symbolnum indexes `symbols`, a non-extern one names a
    // 1-based section. The relocation-application fast paths index these
    // without bounds checks, so a malformed object must be rejected now.
    let nsyms = u32::try_from(symbols.len()).map_err(|e| int_context(e, "too many Mach-O symbols"))?;
    let nsects = u32::try_from(sections.len()).map_err(|e| int_context(e, "too many Mach-O sections"))?;
    if has_symtab {
        let strtab_end = strtab_off + strtab_len;
        validate_string_table(name.as_str(), &data[strtab_off..strtab_end], "string table")?;
    }
    // A symbol defined in a section names it via n_sect (1-based); the layout
    // indexes `sections`/`placements` by n_sect-1, so it must be in range.
    let mut has_indirect_symbols = false;
    let mut has_weak_definitions = false;
    for (index, sym) in symbols.iter().enumerate() {
        has_weak_definitions |= !sym.is_stab() && sym.is_ext() && sym.is_weak_def();
        if sym.n_strx as usize >= strtab_len {
            let offset = sym.n_strx;
            bail!("{name}: symbol {index} name offset {offset} is outside its string table");
        }
        // N_TYPE values other than UNDF, ABS, INDR, PBUD and SECT are
        // reserved; reading one as undefined would silently mislink.
        if !sym.is_stab() && !matches!(sym.n_type_field(), N_UNDF | N_ABS | N_INDR | N_PBUD | N_SECT) {
            let base = strtab_off + sym.n_strx as usize;
            let rest = &data[base..strtab_off + strtab_len];
            let end = memchr::memchr(0, rest).unwrap_or(rest.len());
            let symbol = String::from_utf8_lossy(&rest[..end]);
            bail!("{name}: symbol {index} ({symbol}) has reserved type {:#x}", sym.n_type);
        }
        if sym.n_type_field() == N_INDR {
            has_indirect_symbols |= !sym.is_stab() && sym.is_ext();
            let target = usize::try_from(sym.n_value).map_err(|conversion_error| {
                int_context_message(conversion_error, format!("{name}: indirect symbol {index} target is too large"))
            })?;
            if target == 0 || target >= strtab_len {
                bail!("{name}: indirect symbol {index} target offset {} is outside its string table", sym.n_value);
            }
        }
        if sym.is_defined_sect() && (sym.n_sect == 0 || sym.n_sect as u32 > nsects) {
            bail!("{name}: symbol section number {} out of range", sym.n_sect);
        }
        // Output addresses are the placement plus `value - section.addr`; a
        // value outside its section (its end included) would wrap that.
        if sym.is_defined_sect() {
            let section = &sections[usize::from(sym.n_sect) - 1];
            if sym.n_value < section.addr || section.addr.checked_add(section.size).is_none_or(|end| sym.n_value > end)
            {
                bail!("{name}: symbol {index} address {:#x} is outside its section {}", sym.n_value, sym.n_sect);
            }
        }
    }
    let is_arm64 = hdr.cputype == CPU_TYPE_ARM64;
    let is_arm32 = hdr.cputype == CPU_TYPE_ARM;
    for sec in &sections {
        if sec.is_zerofill() && !sec.relocs.is_empty() {
            bail!("{name}: zerofill section cannot contain relocations");
        }
        for (index, r) in sec.relocs.iter().enumerate() {
            validate_relocation_pair(&name, hdr.cputype, &sec.relocs, index)?;
            if is_arm32 && r.r_type() == ARM_RELOC_PAIR {
                let follows_lead = index > 0 && is_arm_pair_lead(sec.relocs[index - 1].r_type());
                if !follows_lead {
                    bail!("{name}: invalid paired relocation at index {index}");
                }
                continue;
            }
            // Prove the complete field here. Relocation application can then
            // use direct fixed-width loads and stores without repeating a
            // bounds branch in the hot loop.
            let Some(field_start) = u64::try_from(r.r_address).ok() else {
                bail!("{name}: relocation address {:#x} outside its section", r.r_address);
            };
            let width = relocation_write_width(hdr.cputype, *r)
                .with_context(|| format!("{name}: invalid relocation at {:#x}", r.r_address))?;
            if field_start.checked_add(width).is_none_or(|field_end| field_end > sec.size) {
                bail!("{name}: relocation field at {:#x} exceeds its section", r.r_address);
            }
            // A normalized scattered entry (and every PAIR) names no symbol
            // or section in its symbolnum: the address rides in reloc_values.
            // It carries ARM_NORMALIZED_SCATTERED; symbol field 0 without it
            // is R_ABS, resolved from the field content at apply time.
            let arm_scattered = is_arm32
                && !r.is_extern()
                && r.symbolnum() & bald_macho_types::ARM_NORMALIZED_SCATTERED != 0
                && matches!(r.r_type(), 0..=3 | 5..=9);
            let arm_abs = is_arm32 && !r.is_extern() && r.symbolnum() == 0 && matches!(r.r_type(), 0..=3 | 5..=9);
            if r.is_extern() {
                if r.symbolnum() >= nsyms {
                    bail!("{name}: relocation symbol index {} out of range", r.symbolnum());
                }
            } else if is_arm64 && r.r_type() == ARM64_RELOC_ADDEND {
                // A PSEUDO-relocation: its r_symbolnum field is a 24-bit
                // addend for the following relocation, not a symbol or section
                // index, so the range check below does not apply to it.
            } else if arm_scattered || arm_abs {
                // Resolved from its reloc_values address (scattered) or its
                // field content (R_ABS) at apply time.
            } else if r.symbolnum() == 0 || r.symbolnum() > nsects {
                bail!("{name}: relocation section index {} out of range", r.symbolnum());
            }
        }
    }

    let strtab_end = strtab_off + strtab_len;
    let (sym_name_lens, sym_name_hashes) = symbols
        .iter()
        .map(|sym| {
            let base = strtab_off + sym.n_strx as usize;
            if sym.n_strx == 0 || base >= strtab_end {
                return (0, bald_name_table::hash_bytes(b""));
            }
            let rest = &data[base..strtab_end];
            // LC_SYMTAB's strsize is u32, so every position in its validated
            // string-table slice is representable without another check.
            let len = memchr::memchr(0, rest).unwrap();
            (len as u32, bald_name_table::hash_bytes(&rest[..len]))
        })
        .unzip();

    Ok(MachoObject {
        signature_reuse: None,
        copy_hashes: None,
        name,
        data,
        cputype: hdr.cputype,
        cpusubtype: hdr.cpusubtype,
        flags: hdr.flags,
        layout_order: 0,
        platform,
        minimum_os,
        linker_options,
        optimization_hints,
        data_in_code,
        sym_sect: symbols
            .iter()
            .map(|symbol| InputSectionId::from_usize_unchecked(usize::from(symbol.n_sect.saturating_sub(1))))
            .collect(),
        sections,
        symbols,
        has_indirect_symbols,
        has_weak_definitions,
        lto_generated: false,
        lto_weak_losers: None,
        sym_name_lens,
        sym_name_hashes,
        strtab_off,
        strtab_len,
    })
}

#[cfg(test)]
mod optimization_hint_tests {
    use super::*;

    fn object(payload: &[u8]) -> Vec<u8> {
        let mut bytes: Vec<u8> = [
            MH_MAGIC_64,
            CPU_TYPE_ARM64 as u32,
            0,
            MH_OBJECT,
            1,
            16,
            0,
            0,
            LC_LINKER_OPTIMIZATION_HINT,
            16,
            48,
            payload.len() as u32,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
        bytes.extend_from_slice(payload);
        bytes
    }

    #[test]
    fn decodes_hint_arguments_with_absolute_command_offsets() {
        let bytes = object(&[LOH_ARM64_ADRP_ADRP, 2, 0x80, 0x20, 0x84, 0x20, 0]);
        let parsed = parse_bytes("hints.o".into(), &bytes).unwrap();
        assert_eq!(parsed.optimization_hints.len(), 1);
        assert_eq!(parsed.optimization_hints[0].kind, LOH_ARM64_ADRP_ADRP);
        assert_eq!(parsed.optimization_hints[0].args, [4096, 4100, 0]);
    }

    #[test]
    fn malformed_hints_preserve_boundary_and_overflow_diagnostics() {
        for (payload, reason) in [
            (&[0x80][..], "truncated"),
            (&[0x80; 10][..], "truncated"),
            (&[0x80; 11][..], "overflowing"),
            (&[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 2][..], "overflowing"),
        ] {
            let mut bytes = object(payload);
            // Bytes outside the command's payload cannot terminate its ULEB.
            bytes.push(0);
            let error = match parse_bytes("hints.o".into(), &bytes) {
                Ok(_) => panic!("malformed hint was accepted"),
                Err(error) => error,
            };
            assert_eq!(error.to_string(), format!("{reason} ULEB in linker optimization hints"));
        }
    }
}

#[cfg(test)]
mod armv7_parse_tests {
    use super::*;

    fn put(b: &mut [u8; 400], off: usize, v: u32) {
        b[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }
    fn put_name(b: &mut [u8; 400], off: usize, s: &str) {
        b[off..off + s.len()].copy_from_slice(s.as_bytes());
    }

    /// A minimal armv7 object: one BR22 to an import, one scattered
    /// HALF_SECTDIFF/PAIR, and a `__nl_symbol_ptr` slot bound indirectly.
    #[test]
    fn parses_32_bit_object_scattered_pairs_and_indirect_slots() {
        let mut b = [0u8; 400];
        put(&mut b, 0, MH_MAGIC);
        put(&mut b, 4, CPU_TYPE_ARM as u32);
        put(&mut b, 8, 9); // CPU_SUBTYPE_ARM_V7
        put(&mut b, 12, MH_OBJECT);
        put(&mut b, 16, 3); // ncmds
        put(&mut b, 20, 296); // sizeofcmds: 192 + 24 + 80
        put(&mut b, 24, 0x2000);
        // LC_SEGMENT with two sections.
        put(&mut b, 28, LC_SEGMENT);
        put(&mut b, 32, 192);
        put(&mut b, 28 + 48, 2); // nsects
        // Section 1: __TEXT,__text, 3 relocations.
        put_name(&mut b, 84, "__text");
        put_name(&mut b, 100, "__TEXT");
        put(&mut b, 84 + 36, 8); // size
        put(&mut b, 84 + 40, 324); // offset
        put(&mut b, 84 + 44, 2); // align
        put(&mut b, 84 + 48, 336); // reloff
        put(&mut b, 84 + 52, 3); // nreloc
        put(&mut b, 84 + 56, 0x8000_0400); // flags
        // Section 2: __DATA,__nl_symbol_ptr.
        put_name(&mut b, 152, "__nl_symbol_ptr");
        put_name(&mut b, 168, "__DATA");
        put(&mut b, 152 + 32, 8); // addr
        put(&mut b, 152 + 36, 4); // size
        put(&mut b, 152 + 40, 332); // offset
        put(&mut b, 152 + 44, 2); // align
        put(&mut b, 152 + 56, 0x6); // flags: S_NON_LAZY_SYMBOL_POINTERS
        // LC_SYMTAB.
        put(&mut b, 220, LC_SYMTAB);
        put(&mut b, 224, 24);
        put(&mut b, 228, 360); // symoff
        put(&mut b, 232, 2); // nsyms
        put(&mut b, 236, 388); // stroff
        put(&mut b, 240, 9); // strsize
        // LC_DYSYMTAB: one indirect symbol at 384.
        put(&mut b, 244, LC_DYSYMTAB);
        put(&mut b, 248, 80);
        put(&mut b, 244 + 56, 384);
        put(&mut b, 244 + 60, 1);
        // Relocations at 336: BR22, scattered HALF_SECTDIFF, scattered PAIR.
        put(&mut b, 336, 0);
        put(&mut b, 340, (6 << 28) | (2 << 25) | (1 << 24) | (1 << 27) | 1);
        put(&mut b, 344, 0x8000_0000 | (2 << 28) | (9 << 24) | 4);
        put(&mut b, 348, 0); // S_in = __text start
        put(&mut b, 352, 0x8000_0000 | (2 << 28) | (1 << 24) | 0xbeef);
        put(&mut b, 356, 8); // B_in
        // Symbols at 360 (12-byte nlists), indirect table, string table.
        put(&mut b, 364, 0x0000_010f); // _main: N_SECT|N_EXT in section 1
        put(&mut b, 372, 1); // _ext_fn name offset
        put(&mut b, 376, 0x01); // N_UNDF|N_EXT
        put(&mut b, 384, 1);
        b[388..397].copy_from_slice(b"\0_ext_fn\0");

        let obj = parse_bytes("armv7.o".into(), &b).unwrap();
        assert_eq!(obj.cputype, CPU_TYPE_ARM);
        assert_eq!(obj.cpusubtype, 9);
        assert_eq!(obj.sym_name(&obj.symbols[1]), b"_ext_fn");
        let text = &obj.sections[0];
        assert_eq!(text.relocs.len(), 3);
        assert_eq!(text.relocs[0].r_type(), 6);
        assert!(text.relocs[0].is_extern());
        assert_eq!(text.relocs[0].symbolnum(), 1);
        assert_eq!(text.relocs[1].r_type(), 9);
        assert_eq!(text.relocs[1].symbolnum(), bald_macho_types::ARM_NORMALIZED_SCATTERED);
        assert_eq!(text.reloc_value(1), 0);
        assert_eq!(text.relocs[2].r_type(), ARM_RELOC_PAIR);
        assert_eq!(text.relocs[2].r_address, 4);
        assert_eq!(text.reloc_value(2), 8);
        let slots = &obj.sections[1];
        assert_eq!(slots.relocs.len(), 1);
        assert_eq!(slots.relocs[0].r_type(), 0);
        assert_eq!(slots.relocs[0].field_width(), 4);
        assert!(slots.relocs[0].is_extern());
        assert_eq!(slots.relocs[0].symbolnum(), 1);
    }
}
