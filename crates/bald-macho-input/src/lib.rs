//! Mach-O objects carry a single anonymous `LC_SEGMENT` or `LC_SEGMENT_64` holding every
//! section; we flatten that into one section list.

use anyhow::{Context, Result, bail};
use bald_error::ResultExt as _;
use bald_error::implementation::integer_context as int_context;
use bald_error_core::ErrorKind;

use bald_macho_ids::{InputSectionId, SymbolId};
use bald_macho_object_checks::{
    bad_name, check_contents, check_unwind, faulty_symbol, measure_names, misaligned, natural_alignment, prefetch_text,
    read_symbols, symbol_fault,
};
use bald_macho_read::{array_bounds, command_iter, is_macho, read_at, validate_string_table};
use bald_macho_types::{
    CPU_TYPE_ARM, DysymtabCommand, LC_DYSYMTAB, LC_LINKER_OPTIMIZATION_HINT, LC_LINKER_OPTION, LC_SEGMENT,
    LC_SEGMENT_64, LC_SYMTAB, MH_MAGIC, MH_OBJECT, MachHeader64, N_INDR, Nlist64, RelocationInfo,
    S_ATTR_PURE_INSTRUCTIONS, SECTION_TYPE, Section64, SymtabCommand,
};

use bald_macho_section_name::SectionName;

use bald_macho_read::hints::MachoLoh;
use bald_macho_references::{Holder, References};

use bald_macho_read::relocations;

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
    /// Most sections borrow their bytes and need no ARM relocation metadata.
    pub extras: Option<Box<SectionExtras>>,
}

#[derive(Default)]
pub struct SectionExtras {
    /// Scattered ARM values and PAIR addends, indexed like `relocs`.
    /// An empty vector means every value is zero.
    pub reloc_values: Vec<i32>,
    /// Contents replaced by the linker, e.g. when pruning `__eh_frame`.
    pub rewritten: Option<Vec<u8>>,
}

#[cfg(target_pointer_width = "64")]
const _: [(); 104] = [(); std::mem::size_of::<MachoSection>()];

type Pointed = (InputSectionId, u64);

/// [`MachoObject::pointer_symbol`] for a walk over one object's records,
/// which tend to name the same few personalities. Cache misses too,
/// bypassing the map entirely for relocations that give the symbol index
/// directly.
#[derive(Default)]
pub struct PointerSymbols {
    /// The usual single personality needs neither hashing nor a heap allocation.
    first: Option<(Pointed, Option<SymbolId>)>,
    others: Option<std::collections::HashMap<Pointed, Option<SymbolId>>>,
}

impl PointerSymbols {
    #[inline]
    pub fn find(&mut self, object: &MachoObject<'_>, bytes: &[u8], r: &RelocationInfo) -> Option<SymbolId> {
        if r.is_extern() {
            return Some(SymbolId::from_raw(r.symbolnum()));
        }
        let (section, address) = MachoObject::pointed(bytes, r)?;
        self.known(object, section, address)
    }

    fn known(&mut self, object: &MachoObject<'_>, section: InputSectionId, address: u64) -> Option<SymbolId> {
        let key = (section, address);
        let (initial, symbol) = *self.first.get_or_insert_with(|| (key, object.symbol_at(section, address)));
        if key == initial {
            return symbol;
        }
        let known = self.others.get_or_insert_with(std::collections::HashMap::new);
        *known.entry(key).or_insert_with(|| object.symbol_at(section, address))
    }
}

impl MachoObject<'_> {
    /// A local ARM relocation can name a section instead of a symbol. Its
    /// encoded address lacks the Thumb bit even when used as a function pointer.
    pub fn thumb_at(&self, address: u64) -> bool {
        self.cputype == CPU_TYPE_ARM
            && self.symbols.iter().any(|s| {
                s.n_value == address && s.is_defined_sect() && s.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0
            })
    }
}
impl MachoSection {
    pub fn extras_mut(&mut self) -> &mut SectionExtras {
        self.extras.get_or_insert_with(Box::default)
    }
    pub fn rewritten(&self) -> Option<&[u8]> {
        self.extras.as_ref()?.rewritten.as_deref()
    }
    pub fn reloc_values(&self) -> &[i32] {
        self.extras.as_ref().map_or(&[], |extra| &extra.reloc_values)
    }

    /// The scattered second word for `relocs[index]`, or zero.
    #[inline]
    pub fn reloc_value(&self, index: usize) -> i32 {
        self.reloc_values().get(index).copied().unwrap_or(0)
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
        // Like in_segment, compare the inline field for known kinds.
        match kind.name() {
            Some(name) => self.sectname == name,
            None => kind.is(&self.sectname),
        }
    }
    /// Padding needed to preserve this atom's original alignment modulus.
    /// Input exponents have already been checked to be below 32.
    pub fn alignment_padding(&self, address: u64) -> u64 {
        self.alignment_modulus().wrapping_sub(address) & ((1u64 << self.align_pow2) - 1)
    }
    /// The atom's address has to leave the same remainder as this when divided by the alignment.
    #[inline]
    pub fn alignment_modulus(&self) -> u64 {
        if self.sect_type() == bald_macho_types::S_CSTRING_LITERALS { 0 } else { self.alignment_offset }
    }

    /// Legacy compilers mark DWARF frames coalesced; modern compilers use
    /// regular sections. Both describe the same frame stream.
    #[inline]
    pub fn compatible_type(&self, flags: u32) -> bool {
        let kind = flags & SECTION_TYPE;
        self.sect_type() == kind
            // A -r output writes indirect pointers and stubs as plain relocated
            // data, which is what a link makes of them anyway.
            || matches!((self.sect_type(), kind), (0, indirect) | (indirect, 0) if matches!(
                indirect,
                bald_macho_types::S_NON_LAZY_SYMBOL_POINTERS
                    | bald_macho_types::S_LAZY_SYMBOL_POINTERS
                    | bald_macho_types::S_SYMBOL_STUBS
                    | bald_macho_types::S_THREAD_LOCAL_VARIABLE_POINTERS
            ))
            || (self.in_segment(bald_macho_types::Segment::Text)
                && self.is_section(bald_macho_types::SectionKind::EhFrame)
                && matches!(self.sect_type(), 0 | 0xb)
                && matches!(kind, 0 | 0xb))
    }
    pub fn sect_type(&self) -> u32 {
        self.flags & SECTION_TYPE
    }
    pub fn is_zerofill(&self) -> bool {
        bald_macho_types::is_zerofill_type(self.flags)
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

/// A symbol spelling together with its raw-byte interning hash. Only this
/// parser can attach a cached hash. Copied and synthetic symbols hash their
/// own spelling.
///
/// ```compile_fail,E0451
/// let _ = bald_macho_input::SymbolName { bytes: b"_name", hash: 7 };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolName<'a> {
    bytes: &'a [u8],
    hash: u64,
}

impl<'a> SymbolName<'a> {
    #[inline]
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, hash: bald_name_table::hash_bytes(bytes) }
    }
    #[inline]
    pub fn bytes(self) -> &'a [u8] {
        self.bytes
    }
    #[inline]
    pub fn raw_hash(self) -> u64 {
        self.hash
    }
}

pub struct MachoObject<'link> {
    /// Shared digests for copied inputs.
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
    /// The modification time, in seconds, of the `-object_path_lto` file a
    /// generated object was written to; zero when it was not written.
    pub lto_mtime: u32,
    /// Native weak copies preempted by earlier IR; retain their atoms for local references.
    pub lto_weak_losers: Option<Box<Vec<usize>>>,
    /// Those are weak copies that better ones outrank instead: nothing keeps their atoms.
    pub outranked: bool,
    pub sections: Vec<MachoSection>,
    pub symbols: Vec<Nlist64>,
    /// What the relocations refer to, as parsed.
    pub references: Box<References>,
    /// Allows ordinary links to skip the object-alias scan entirely.
    pub has_indirect_symbols: bool,
    sym_name_lens: Box<[u32]>,
    /// The first byte of each name, or zero: many passes ask only whether a
    /// symbol is a label, and its name is mostly out of cache.
    sym_name_starts: Box<[u8]>,
    /// Computed with name lengths during parsing, reused before input symbol
    /// names are rewritten. Parallel to the original symbol table.
    sym_name_hashes: Box<[u64]>,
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
    pub fn lto_weak_anchors(&self) -> impl Fn(usize) -> bool + '_ {
        let row = |index: usize| (self.sym_sect[index].index(), self.symbols[index].n_value, index);
        let mut losers: Vec<_> = (self.lto_weak_losers.iter().filter(|_| !self.outranked).flat_map(|rows| rows.iter()))
            .map(|&loser| row(loser))
            .collect();
        losers.sort_unstable();
        move |index| {
            let label = row(index);
            let next = losers.get(losers.partition_point(|loser| *loser <= label));
            next.is_some_and(|loser| (loser.0, loser.1) == (label.0, label.1))
        }
    }

    /// Borrow the input, leaving the object free for concurrent atom splitting.
    pub fn symbol_names(&self) -> Vec<SymbolName<'link>> {
        self.symbol_name_iter().collect()
    }

    pub fn symbol_name_iter(&self) -> impl Iterator<Item = SymbolName<'link>> + '_ {
        self.symbols.iter().map(|sym| self.sym_name_hashed(sym))
    }

    /// Fetch the start of the name of the symbol at `index`, if there is
    /// one, into the cache, for a loop about to read it.
    #[inline]
    pub fn prefetch_name(&self, index: usize) {
        let name = self.symbols.get(index).and_then(|symbol| self.data.get(self.strtab_off + symbol.n_strx as usize..));
        if let Some(name) = name {
            prefetch_text(name);
        }
    }
}

impl<'link> MachoObject<'link> {
    /// Read the relocations of the debug information, which parsing leaves
    /// out as only a `-r` output needs them: they are a third of a Rust
    /// debug build's. No section may have been split yet.
    pub fn read_debug_relocations(&mut self) -> Result<()> {
        let header = bald_macho_read::read_header(self.data)?;
        let is32 = header.magic == MH_MAGIC;
        let (symbols, count) = (self.symbols.len() as u32, self.sections.len() as u32);
        let mut index = 0;
        for (_, command, bytes) in command_iter(self.data, &header)? {
            if command.cmd != if is32 { LC_SEGMENT } else { LC_SEGMENT_64 } {
                continue;
            }
            for section in bald_macho_read::section_headers(bytes, is32)? {
                let section = section?;
                if relocations::is_dwarf(&section) && section.nreloc != 0 {
                    let (relocs, values) = relocations::read(&self.name, self.data, &section, is32)?;
                    let target = &mut self.sections[index];
                    target.relocs = relocs;
                    if !values.is_empty() {
                        target.extras_mut().reloc_values = values;
                    }
                    relocations::validate(&self.name, self.cputype, &target.relocs, target.size, (symbols, count))?;
                }
                index += 1;
            }
        }
        Ok(())
    }

    /// Legacy x86 objects may spell a simulator's device platform. That
    /// compatibility is within one OS family, never across Apple OSes.
    pub fn validate_platform(&self, expected: u32) -> Result<()> {
        let found = u32::from(self.platform);
        if found == 0 || expected == 0 || found == expected || bald_macho_read::supports_platform(self.data, expected)?
        {
            return Ok(());
        }
        let name = bald_macho_read::platform_name;
        bail!("{} has platform {}, which is different from target platform {}", self.name, name(found), name(expected))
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
        let sdk = bald_macho_read::sdk_version(self.data).unwrap_or(self.minimum_os);
        Some((u32::from(self.platform), self.minimum_os, sdk))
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
            extras: None,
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

    #[inline]
    pub fn sym_name_hashed(&self, sym: &Nlist64) -> SymbolName<'link> {
        let bytes = self.sym_name(sym);
        match self.parsed_index(sym).and_then(|i| self.sym_name_hashes.get(i)) {
            Some(&hash) => SymbolName { bytes, hash },
            None => SymbolName::new(bytes),
        }
    }

    /// The first byte of `sym`'s name, or zero for an empty one.
    #[inline]
    pub fn name_start(&self, sym: &Nlist64) -> u8 {
        match self.parsed_index(sym).and_then(|index| self.sym_name_starts.get(index)) {
            Some(&start) => start,
            None => self.sym_name(sym).first().copied().unwrap_or(0),
        }
    }

    /// The first byte of the name of the symbol at `index`, or zero for an
    /// empty one.
    #[inline]
    pub fn name_start_at(&self, index: usize) -> u8 {
        match self.sym_name_starts.get(index) {
            Some(&start) => start,
            None => self.sym_name(&self.symbols[index]).first().copied().unwrap_or(0),
        }
    }

    /// Whether `sym` has no name but an assembler's temporary one, which
    /// output symbol tables leave out.
    #[inline]
    pub fn is_temporary(&self, sym: &Nlist64) -> bool {
        matches!(self.name_start(sym), 0 | b'L' | b'l')
    }

    pub fn sym_name(&self, sym: &Nlist64) -> &'link [u8] {
        let base = self.strtab_off + sym.n_strx as usize;
        if sym.n_strx == 0 || base >= self.strtab_off + self.strtab_len {
            return b"";
        }
        let rest = &self.data[base..self.strtab_off + self.strtab_len];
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
        let (section, address) = Self::pointed(bytes, r)?;
        self.symbol_at(section, address)
    }

    /// Where a pointer goes whose relocation names a section.
    fn pointed(bytes: &[u8], r: &RelocationInfo) -> Option<Pointed> {
        let section = InputSectionId::from_macho_ordinal(r.symbolnum())?;
        let at = usize::try_from(r.r_address).ok()?;
        let address = match r.field_width() {
            8 => bald_binary_read::read_u64_le(bytes, at)?,
            4 => u64::from(bald_binary_read::read_u32_le(bytes, at)?),
            _ => return None,
        };
        Some((section, address))
    }

    fn symbol_at(&self, section: InputSectionId, address: u64) -> Option<SymbolId> {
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
        if let Some(b) = sec.rewritten() {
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
    let object = parse_bytes_impl(&name, data).map_err(|error| bald_macho_read::error_in(&name, error));
    object.map(|object| MachoObject { name, ..object }).with_kind(ErrorKind::InvalidInput)
}

/// What the load commands of an object lead to.
#[derive(Default)]
struct Tables {
    sections: Vec<MachoSection>,
    /// `reserved1` of each section: for a section of pointers, the first of
    /// its entries in the indirect symbol table.
    reserved1: Vec<u32>,
    symbols: Vec<Nlist64>,
    /// Where the string table is, and its size. It is in the file, and ends
    /// with a NUL if there are symbols.
    strings: (usize, usize),
    indirect: Option<(u32, u32)>,
    platform: u8,
    minimum_os: u32,
    linker_options: Vec<Vec<String>>,
    optimization_hints: Vec<MachoLoh>,
    data_in_code: (u32, u32),
}

/// The object of file `name`, which the caller stores in it.
fn parse_bytes_impl<'a>(name: &str, data: &'a [u8]) -> Result<MachoObject<'a>> {
    let (hdr, tables) = read_tables(name, data)?;
    // Relocations are validated here, once both the symbol and section tables
    // are known (their load commands can appear in either order): an extern
    // relocation's symbolnum indexes `symbols`, a non-extern one names a
    // 1-based section. The relocation-application fast paths index these
    // without bounds checks, so a malformed object must be rejected now.
    let nsyms = u32::try_from(tables.symbols.len()).map_err(|e| int_context(e, "too many Mach-O symbols"))?;
    let nsects = u32::try_from(tables.sections.len()).map_err(|e| int_context(e, "too many Mach-O sections"))?;
    let (strtab_off, strtab_len) = tables.strings;
    let strings = &data[strtab_off..strtab_off + strtab_len];
    let kinds = check_symbols(name, strings, &tables.symbols, &tables.sections)?;
    let references = check_relocations(name, hdr.cputype, &tables.sections, (nsyms, nsects))?;
    let names = measure_names(strings, &tables.symbols);
    Ok(MachoObject {
        copy_hashes: None,
        name: String::new(),
        data,
        cputype: hdr.cputype,
        cpusubtype: hdr.cpusubtype,
        flags: hdr.flags,
        layout_order: 0,
        platform: tables.platform,
        minimum_os: tables.minimum_os,
        linker_options: tables.linker_options,
        optimization_hints: tables.optimization_hints,
        data_in_code: tables.data_in_code,
        sym_sect: tables
            .symbols
            .iter()
            .map(|symbol| InputSectionId::from_usize_unchecked(usize::from(symbol.n_sect.saturating_sub(1))))
            .collect(),
        sections: tables.sections,
        symbols: tables.symbols,
        references: Box::new(references),
        has_indirect_symbols: kinds.indirect,
        has_weak_definitions: kinds.weak,
        lto_generated: false,
        lto_mtime: 0,
        lto_weak_losers: None,
        outranked: false,
        sym_name_lens: names.lens.into(),
        sym_name_starts: names.starts.into(),
        sym_name_hashes: names.hashes.into(),
        strtab_off,
        strtab_len,
    })
}

/// The header of an object and what its load commands lead to, with
/// relocations for the slots of the indirect symbol table.
fn read_tables(name: &str, data: &[u8]) -> Result<(MachHeader64, Tables)> {
    if !is_macho(data) || data.len() < 28 {
        bail!("{name}: not a Mach-O object");
    }
    let hdr = bald_macho_read::read_header(data)?;
    if hdr.filetype != MH_OBJECT {
        bail!("{name}: not a Mach-O relocatable object (filetype {})", hdr.filetype);
    }
    let mut tables = read_commands(name, data, &hdr)?;
    let count = tables.symbols.len();
    let is32 = hdr.magic == MH_MAGIC;
    add_slots(name, data, is32, tables.indirect, count, &mut tables.sections, &tables.reserved1)?;
    Ok((hdr, tables))
}

fn read_commands(name: &str, data: &[u8], hdr: &MachHeader64) -> Result<Tables> {
    let mut tables = Tables::default();
    for (_, lc, command) in command_iter(data, hdr)? {
        read_command(name, data, hdr, lc.cmd, command, &mut tables)?;
    }
    Ok(tables)
}

/// Which kinds of symbols an object has.
struct Kinds {
    /// Aliases for other names (N_INDR).
    indirect: bool,
    weak: bool,
}

fn check_symbols(name: &str, strings: &[u8], symbols: &[Nlist64], sections: &[MachoSection]) -> Result<Kinds> {
    let mut kinds = Kinds { indirect: false, weak: false };
    for (index, sym) in symbols.iter().enumerate() {
        let named = !sym.is_stab() && sym.is_ext();
        kinds.weak |= named && sym.is_weak_def();
        kinds.indirect |= named && sym.n_type_field() == N_INDR;
        if let Some(fault) =
            symbol_fault(sym, strings.len(), |number| sections.get(number).map(|sec| (sec.addr, sec.size)))
        {
            return Err(faulty_symbol(name, strings, index, sym, fault));
        }
    }
    Ok(kinds)
}

fn check_relocations(name: &str, cputype: i32, sections: &[MachoSection], counts: (u32, u32)) -> Result<References> {
    let mut references = References::new(cputype, counts.0 as usize, sections.len());
    for sec in sections {
        if sec.is_zerofill() && !sec.relocs.is_empty() {
            bail!("{name}: zerofill section cannot contain relocations");
        }
        relocations::validate(name, cputype, &sec.relocs, sec.size, counts)?;
        references.note(Holder::of(&sec.segname, &sec.sectname), &sec.relocs);
    }
    Ok(references)
}

/// Read what the load command `code` leads to into `tables`.
fn read_command(
    name: &str,
    data: &[u8],
    hdr: &MachHeader64,
    code: u32,
    command: &[u8],
    tables: &mut Tables,
) -> Result<()> {
    let is32 = hdr.magic == MH_MAGIC;
    match code {
        bald_macho_types::LC_BUILD_VERSION => {
            let version: bald_macho_types::BuildVersionCommand = read_at(command, 0, "LC_BUILD_VERSION")?;
            tables.platform =
                u8::try_from(version.platform).map_err(|e| int_context(e, "unrecognized Mach-O platform"))?;
            tables.minimum_os = version.minos;
        }
        0x24 | 0x25 | 0x2f | 0x30 => {
            let _: u32 = read_at(command, 12, "LC_VERSION_MIN SDK")?;
            tables.minimum_os = read_at(command, 8, "LC_VERSION_MIN version")?;
            let device = match code {
                0x24 => 1,
                0x25 => 2,
                0x2f => 3,
                _ => 4,
            };
            let simulator = device != 1 && hdr.cputype == bald_macho_types::CPU_TYPE_X86_64;
            tables.platform = if simulator { device + 5 } else { device };
        }
        LC_SEGMENT_64 | LC_SEGMENT if (code == LC_SEGMENT_64) != is32 => {
            read_sections(name, data, command, is32, &mut tables.sections, &mut tables.reserved1)?;
        }
        LC_LINKER_OPTION => {
            let args = bald_macho_read::linker_option(name, command)?;
            if !args.is_empty() {
                tables.linker_options.push(args);
            }
        }
        LC_LINKER_OPTIMIZATION_HINT => {
            bald_macho_read::hints::decode(data, command, &mut tables.optimization_hints)?;
        }
        bald_macho_types::LC_DATA_IN_CODE => {
            let start = read_at::<u32>(command, 8, "LC_DATA_IN_CODE offset")? as usize;
            let size = read_at::<u32>(command, 12, "LC_DATA_IN_CODE size")? as usize;
            if !size.is_multiple_of(8) {
                bail!("{name}: partial data-in-code entry");
            }
            array_bounds::<8>(data, start, size / 8, "data-in-code entries")?;
            tables.data_in_code = (start as u32, (size / 8) as u32);
        }
        LC_DYSYMTAB => {
            let ds: DysymtabCommand = read_at(command, 0, "LC_DYSYMTAB")?;
            tables.indirect = Some((ds.indirectsymoff, ds.nindirectsyms));
        }
        LC_SYMTAB => {
            let table: SymtabCommand = read_at(command, 0, "LC_SYMTAB")?;
            read_symbols(name, data, &table, is32, &mut tables.symbols)?;
            let (start, size) = (table.stroff as usize, table.strsize as usize);
            // The string table must lie within the file; sym_name indexes it.
            let end = array_bounds::<1>(data, start, size, "string table")?;
            validate_string_table(name, &data[start..end], "string table")?;
            tables.strings = (start, size);
        }
        _ => {}
    }
    Ok(())
}

/// Add the sections of a segment command.
fn read_sections(
    name: &str,
    data: &[u8],
    command: &[u8],
    is32: bool,
    sections: &mut Vec<MachoSection>,
    reserved1: &mut Vec<u32>,
) -> Result<()> {
    for section in bald_macho_read::section_headers(command, is32)? {
        let sc = section?;
        let number = u32::try_from(sections.len()).map_err(|e| int_context(e, "too many Mach-O sections"))?;
        read_section(name, data, &sc, is32, InputSectionId::from_u32(number), sections)?;
        reserved1.push(sc.reserved1);
    }
    Ok(())
}

/// Add the section with this header.
#[inline(always)]
fn read_section(
    name: &str,
    data: &[u8],
    sc: &Section64,
    is32: bool,
    number: InputSectionId,
    sections: &mut Vec<MachoSection>,
) -> Result<()> {
    let (relocs, reloc_values) = relocations::read_needed(name, data, sc, is32)?;
    check_contents(name, data, sc)?;
    let segname = SectionName::from_field(&sc.segname).with_context(|| bad_name(name, "segment"))?;
    let sectname = SectionName::from_field(&sc.sectname).with_context(|| bad_name(name, "section"))?;
    // `aligned(1 << 20)` is real; past 2^31 is not, and as
    // ld64.lld does, it is refused rather than clamped.
    if sc.align >= 32 {
        return Err(misaligned(name, sc.align, &segname, &sectname));
    }
    if !is32 {
        check_unwind(name, &sectname, sc.size)?;
    }
    sections.push(MachoSection {
        segname,
        sectname,
        addr: sc.addr,
        size: sc.size,
        offset: sc.offset,
        align_pow2: natural_alignment(sc),
        flags: sc.flags,
        alignment_offset: 0,
        input_section: number,
        relocs,
        extras: beside(reloc_values),
    });
    Ok(())
}

#[inline(always)]
fn beside(reloc_values: Vec<i32>) -> Option<Box<SectionExtras>> {
    if reloc_values.is_empty() {
        return None;
    }
    Some(Box::new(SectionExtras { reloc_values, rewritten: None }))
}

/// Pointer slots named only by the indirect symbol table get relocations.
fn add_slots(
    name: &str,
    data: &[u8],
    is32: bool,
    indirect: Option<(u32, u32)>,
    symbol_count: usize,
    sections: &mut [MachoSection],
    reserved1: &[u32],
) -> Result<()> {
    if sections.iter().any(|sec| sec.size != 0 && bald_macho_indirect_slots::has_indirect_slots(sec.flags)) {
        let indirect =
            indirect.with_context(|| format!("{name}: pointer section without LC_DYSYMTAB indirect symbols"))?;
        array_bounds::<4>(data, indirect.0 as usize, indirect.1 as usize, "indirect symbols")?;
        let ranges: Vec<_> = sections.iter().map(|sec| (sec.addr, sec.size)).collect();
        let object = bald_macho_indirect_slots::Object { name, data, is32, indirect, symbol_count, ranges: &ranges };
        for (sec, &reserved1) in sections.iter_mut().zip(reserved1) {
            if sec.size == 0 || !bald_macho_indirect_slots::has_indirect_slots(sec.flags) {
                continue;
            }
            let section = bald_macho_indirect_slots::Section {
                name: &sec.sectname,
                flags: sec.flags,
                size: sec.size,
                offset: sec.offset,
                reserved1,
            };
            let values = sec.extras.as_mut().map(|extra| &mut extra.reloc_values);
            if let Some(bytes) = bald_macho_indirect_slots::synthesize(&object, &section, &mut sec.relocs, values)? {
                sec.extras_mut().rewritten = Some(bytes);
            }
        }
    }
    Ok(())
}
