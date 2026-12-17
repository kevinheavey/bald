pub mod eh_frame;

use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_name_table::{NameEntry, find, hash_slice};
use hashbrown::HashTable;
use rustc_hash::FxHashMap;

use bald_macho_core::{Arch, BUILD_VERSION_CMD_SIZE, DYSYMTAB_CMD_SIZE, SYMTAB_CMD_SIZE, checked_align_up};
use bald_macho_ids::{InputSectionId, OutputSectionId};
use bald_macho_input::MachoObject;
use bald_macho_types::{
    ARM64_RELOC_SUBTRACTOR, ARM64_RELOC_UNSIGNED, BuildVersionCommand, CPU_SUBTYPE_ARM64E, CPU_SUBTYPE_X86_64_H,
    CPU_TYPE_ARM64, CPU_TYPE_X86_64, DysymtabCommand, LC_BUILD_VERSION, LC_DYSYMTAB, LC_LINKER_OPTION, LC_SEGMENT_64,
    LC_SYMTAB, MH_MAGIC_64, MH_OBJECT, MH_SUBSECTIONS_VIA_SYMBOLS, MachHeader64, N_BNSYM, N_ENSYM, N_FUN, N_GSYM,
    N_OSO, N_SO, N_STSYM, N_UNDF, Nlist64, RelocationInfo, S_ATTR_PURE_INSTRUCTIONS, Section64, SegmentCommand64,
    SymtabCommand, VM_PROT_EXECUTE, VM_PROT_READ, VM_PROT_WRITE, X86_64_RELOC_BRANCH, X86_64_RELOC_SIGNED,
    X86_64_RELOC_SIGNED_1, X86_64_RELOC_SIGNED_2, X86_64_RELOC_SIGNED_4, X86_64_RELOC_SUBTRACTOR,
    X86_64_RELOC_UNSIGNED, to_name16,
};

pub struct OutSect {
    pub segname: String,
    pub sectname: String,
    pub flags: u32,
    pub align_pow2: u32,
    pub size: u64,
    pub addr: u64,
    pub offset: u32,
    pub zerofill: bool,
    /// Assembled contents (empty for zerofill).
    pub bytes: Vec<u8>,
    pub relocs: Vec<RelocationInfo>,
}

impl OutSect {
    /// Whether the output section belongs to `__DWARF`.
    #[inline]
    pub fn is_dwarf(&self) -> bool {
        bald_macho_types::Segment::Dwarf.is(&self.segname)
    }
    #[inline]
    pub fn is_eh_frame(&self) -> bool {
        bald_macho_types::SectionKind::EhFrame.is(&self.sectname)
    }
}

/// Interning for the output string table.
pub struct Strtab {
    bytes: Vec<u8>,
    map: HashTable<StringEntry>,
}

struct StringEntry {
    hash: u64,
    offset: u32,
    len: u32,
}

impl NameEntry<Vec<u8>> for StringEntry {
    type Id = u32;
    fn name<'a>(&'a self, storage: &'a Vec<u8>) -> &'a [u8] {
        let start = self.offset as usize;
        &storage[start..start + self.len as usize]
    }
    fn hash(&self, _: &Vec<u8>) -> u64 {
        self.hash
    }
    fn id(&self) -> u32 {
        self.offset
    }
}

impl Strtab {
    pub fn new() -> Self {
        // Index 0 is the empty string, which is what `n_strx == 0` means.
        Strtab { bytes: vec![0], map: HashTable::new() }
    }
    pub fn intern(&mut self, name: &[u8]) -> Result<u32> {
        if name.is_empty() {
            return Ok(0);
        }
        // With one nonempty name, the complete key follows byte zero.
        // Answer a repeated name without hashing or probing a bucket.
        if self.map.len() == 1 && self.bytes[1..self.bytes.len() - 1] == *name {
            return Ok(1);
        }
        self.intern_hashed(name, hash_slice(name))
    }
    #[inline]
    fn intern_hashed(&mut self, name: &[u8], hash: u64) -> Result<u32> {
        if let Some(off) = find(&self.map, &self.bytes, hash, name) {
            return Ok(off);
        }
        let off =
            u32::try_from(self.bytes.len()).map_err(|e| int_context(e, "Mach-O -r string table exceeds 4 GiB"))?;
        let new_len = self
            .bytes
            .len()
            .checked_add(name.len())
            .and_then(|size| size.checked_add(1))
            .context("Mach-O -r string-table size exceeds usize")?;
        u32::try_from(new_len).map_err(|e| int_context(e, "Mach-O -r string table exceeds 4 GiB"))?;
        self.bytes.extend_from_slice(name);
        self.bytes.push(0);
        self.map.insert_unique(hash, StringEntry { hash, offset: off, len: name.len() as u32 }, |entry| entry.hash);
        Ok(off)
    }
}

impl Default for Strtab {
    fn default() -> Self {
        Self::new()
    }
}

/// Can a section-based relocation of this type be corrected by plain integer
/// arithmetic on its field?
pub fn field_is_plain_integer(arch: Arch, rtype: u8) -> bool {
    match arch {
        // arm64 stores PAGE21/PAGEOFF12/BRANCH26 in instruction immediates.
        Arch::Arm64 => matches!(rtype, ARM64_RELOC_UNSIGNED | ARM64_RELOC_SUBTRACTOR),
        Arch::Arm => rtype == bald_macho_types::ARM_RELOC_VANILLA,
        // Every x86-64 type that can appear without a symbol writes a plain
        // 4- or 8-byte value; GOT/TLV forms are symbol-only by definition.
        Arch::X86_64 => matches!(
            rtype,
            X86_64_RELOC_UNSIGNED
                | X86_64_RELOC_SIGNED
                | X86_64_RELOC_BRANCH
                | X86_64_RELOC_SUBTRACTOR
                | X86_64_RELOC_SIGNED_1
                | X86_64_RELOC_SIGNED_2
                | X86_64_RELOC_SIGNED_4
        ),
    }
}

pub fn is_subtractor(arch: Arch, rtype: u8) -> bool {
    match arch {
        Arch::Arm64 => rtype == ARM64_RELOC_SUBTRACTOR,
        Arch::X86_64 => rtype == X86_64_RELOC_SUBTRACTOR,
        Arch::Arm => false,
    }
}

/// Name of the symbol an `N_INDR` entry aliases: its `n_value` is a string
/// table offset, not an address.
pub fn indr_target<'a>(obj: &'a MachoObject, sym: &Nlist64) -> &'a [u8] {
    let Some(base) = usize::try_from(sym.n_value).ok().and_then(|value| obj.strtab_off.checked_add(value)) else {
        return b"";
    };
    let Some(end) = obj.strtab_off.checked_add(obj.strtab_len) else {
        return b"";
    };
    if sym.n_value == 0 || base >= end {
        return b"";
    }
    let rest = &obj.data[base..end];
    let stop = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
    &rest[..stop]
}

fn stab<const N_DESC: u16>(n_type: u8, n_strx: u32, n_sect: u8, n_value: u64) -> Nlist64 {
    Nlist64 { n_strx, n_type, n_sect, n_desc: N_DESC, n_value }
}

/// Append a debug map, as ld64 does: stabs name each ORIGINAL object
/// (`N_OSO`) and its source (`N_SO`), with an `N_FUN` pair per function
/// giving where it landed HERE, for `dsymutil` to follow back to the objects'
/// DWARF. An input with stabs but no DWARF (an ld64 -r output) has its own
/// map carried over, moved to the new addresses (`translate` maps an input
/// address of object `oi`). They go first in the table, where ld64 puts them,
/// since stabs count as local symbols.
pub fn append_debug_map(
    objects: &[MachoObject],
    strtab: &mut Strtab,
    syms: &mut Vec<Nlist64>,
    located: impl Fn(usize, usize, &Nlist64) -> Option<(u8, u64)>,
    translate: impl Fn(usize, u64) -> Option<(u8, u64)>,
) -> Result<()> {
    let mut oso_paths = bald_macho_debug::OsoPathResolver::default();
    for (oi, obj) in objects.iter().enumerate() {
        if !obj.sections.iter().any(|s| s.in_segment(bald_macho_types::Segment::Dwarf)) {
            if obj.symbols.iter().any(Nlist64::is_stab) {
                forward_stabs(obj, strtab, syms, |value| translate(oi, value))?;
            }
            continue;
        }
        // Where the compile unit says it came from; the object's own path is
        // a serviceable stand-in when the DWARF cannot be read.
        //
        // Three N_SO entries open a unit, as ld64 writes them: an empty one,
        // then the directory (trailing slash included), then the base name.
        let src = bald_macho_debug::dwarf_source_path(obj).unwrap_or_else(|| obj.name.clone());
        syms.push(stab::<0>(N_SO, 0, 1, 0));
        let (dir, base) = match src.rfind('/') {
            Some(k) => (&src[..k + 1], &src[k + 1..]),
            None => ("", src.as_str()),
        };
        if !dir.is_empty() {
            syms.push(stab::<0>(N_SO, strtab.intern(dir.as_bytes())?, 0, 0));
        }
        syms.push(stab::<0>(N_SO, strtab.intern(base.as_bytes())?, 0, 0));
        // N_OSO names the object to read DWARF from. Its value is a timestamp
        // ld64 uses to detect a stale object; 0 disables that check, which is
        // what keeps the output reproducible.
        let oso =
            oso_paths.resolve(&obj.name).with_context(|| format!("cannot resolve debug object path {}", obj.name))?;
        syms.push(stab::<1>(N_OSO, strtab.intern(&oso)?, obj.cpusubtype as u8, oso_paths.timestamp(&obj.name, obj)?));

        // One entry per defined symbol, mapping it to where it landed. A
        // function needs its SIZE too, as a second N_FUN with an empty name.
        // After atom splitting the atom IS the section, so its size is the
        // function's — no gap-to-the-next-symbol guess needed.
        let mut by_sect: FxHashMap<InputSectionId, Vec<(u64, usize)>> = FxHashMap::default();
        for (syi, sym) in obj.symbols.iter().enumerate() {
            if sym.is_common() {
                // A partial link retains tentative storage as a common symbol.
                // A sectionless GSYM lets the final linker describe its eventual
                // allocation while keeping this declaration's source owner.
                if let Some((section, address)) = located(oi, syi, sym) {
                    syms.push(stab::<0>(N_GSYM, strtab.intern(obj.sym_name(sym))?, section, address));
                }
                continue;
            }
            if sym.is_stab() || !sym.is_defined_sect() {
                continue;
            }
            let name = obj.sym_name(sym);
            if name.is_empty() || name.starts_with(b"L") || name.starts_with(b"l") {
                continue;
            }
            by_sect.entry(obj.sym_sect[syi]).or_default().push((sym.n_value, syi));
        }
        let mut sects: Vec<InputSectionId> = by_sect.keys().copied().collect();
        sects.sort_unstable();
        for section_id in sects {
            let si = section_id.index();
            let Some(in_sec) = obj.sections.get(si) else {
                continue;
            };
            let mut group = by_sect.remove(&section_id).unwrap_or_default();
            group.sort_unstable();
            let is_code = in_sec.flags & S_ATTR_PURE_INSTRUCTIONS != 0;
            for (k, &(value, syi)) in group.iter().enumerate() {
                let sym = &obj.symbols[syi];
                // A definition that was left out has no address to name.
                let Some((n_sect, addr)) = located(oi, syi, sym) else {
                    continue;
                };
                let name = strtab.intern(obj.sym_name(sym))?;
                if is_code {
                    let section_end =
                        in_sec.addr.checked_add(in_sec.size).context("Mach-O -r debug-map section end exceeds u64")?;
                    let end = group.get(k + 1).map(|&(v, _)| v).unwrap_or(section_end);
                    // N_BNSYM/N_ENSYM bracket the pair, both carrying the
                    // function's ADDRESS, as ld64 writes them; ld64's own
                    // reader requires them.
                    syms.push(stab::<0>(N_BNSYM, 0, n_sect, addr));
                    syms.push(stab::<0>(N_FUN, name, n_sect, addr));
                    syms.push(stab::<0>(N_FUN, 0, 0, end.saturating_sub(value)));
                    syms.push(stab::<0>(N_ENSYM, 0, n_sect, addr));
                } else {
                    let n_type = if sym.is_ext() { N_GSYM } else { N_STSYM };
                    syms.push(stab::<0>(n_type, name, n_sect, addr));
                }
            }
        }
        // Closes the compile unit.
        syms.push(stab::<0>(N_SO, 0, 1, 0));
    }
    Ok(())
}

/// Carry an input's own debug map over, dropping the rows of functions and
/// data whose atoms were left out.
fn forward_stabs(
    obj: &MachoObject,
    strtab: &mut Strtab,
    syms: &mut Vec<Nlist64>,
    translate: impl Fn(u64) -> Option<(u8, u64)>,
) -> Result<()> {
    let mut omitted = false;
    for sym in obj.symbols.iter().filter(|sym| sym.is_stab()) {
        let name = obj.sym_name(sym);
        let mut out = *sym;
        out.n_strx = if name.is_empty() { 0 } else { strtab.intern(name)? };
        if sym.n_type == N_FUN && name.is_empty() {
            // The size row of the function just named.
            if omitted {
                continue;
            }
        } else if sym.n_sect != 0 && !matches!(sym.n_type, N_SO | N_OSO) {
            let Some((n_sect, n_value)) = translate(sym.n_value) else {
                omitted |= sym.n_type == N_FUN;
                continue;
            };
            if sym.n_type == N_FUN {
                omitted = false;
            }
            out.n_sect = n_sect;
            out.n_value = n_value;
        }
        syms.push(out);
    }
    Ok(())
}

pub struct OutputSpec<'a> {
    pub objects: &'a [MachoObject<'a>],
    pub arch: Arch,
    pub platform_version: (u32, u32, u32),
    pub placements: &'a bald_macho_core::MachoPlacements,
    pub out: &'a mut [OutSect],
    pub order: &'a [OutputSectionId],
    pub max_align: u32,
    pub filesize: u64,
    pub vmsize: u64,
    pub syms: &'a [Nlist64],
    pub strtab: &'a Strtab,
}

mod partial {
    use super::OutSect;

    /// A partial link has no indirect symbol table. Keep the original
    /// section private so the header writer can only read adjusted flags.
    #[repr(transparent)]
    pub(super) struct TableFreeSection<'a>(&'a OutSect);

    impl OutSect {
        pub(super) fn table_free(&self) -> TableFreeSection<'_> {
            TableFreeSection(self)
        }
    }

    impl TableFreeSection<'_> {
        pub(super) fn sectname(&self) -> &str {
            &self.0.sectname
        }
        pub(super) fn segname(&self) -> &str {
            &self.0.segname
        }
        pub(super) fn addr(&self) -> u64 {
            self.0.addr
        }
        pub(super) fn size(&self) -> u64 {
            self.0.size
        }
        pub(super) fn offset(&self) -> u32 {
            self.0.offset
        }
        pub(super) fn align_pow2(&self) -> u32 {
            self.0.align_pow2
        }
        pub(super) fn flags(&self) -> u32 {
            let flags = self.0.flags;
            use bald_macho_types::{
                S_LAZY_SYMBOL_POINTERS, S_NON_LAZY_SYMBOL_POINTERS, S_SYMBOL_STUBS, S_THREAD_LOCAL_VARIABLE_POINTERS,
                SECTION_TYPE,
            };
            match flags & SECTION_TYPE {
                S_NON_LAZY_SYMBOL_POINTERS
                | S_LAZY_SYMBOL_POINTERS
                | S_SYMBOL_STUBS
                | S_THREAD_LOCAL_VARIABLE_POINTERS => flags & !SECTION_TYPE,
                _ => flags,
            }
        }
    }
}

fn file_offset(offset: u64) -> Result<u32> {
    u32::try_from(offset).map_err(|_| anyhow::anyhow!("-r output is too large for 32-bit Mach-O file offsets"))
}

fn linker_option_size(option: &[String]) -> Result<u32> {
    let strings = option.iter().try_fold(0usize, |total, value| {
        total
            .checked_add(value.len())
            .and_then(|size| size.checked_add(1))
            .context("Mach-O -r linker-option strings exceed usize")
    })?;
    let strings = u32::try_from(strings).map_err(|e| int_context(e, "Mach-O -r linker-option strings exceed u32"))?;
    let unaligned = 12u32.checked_add(strings).context("Mach-O -r linker-option command exceeds u32")?;
    unaligned.checked_add(7).map(|size| size & !7).context("Mach-O -r linker-option command exceeds u32")
}

// The builder emits locals (including stabs), then defined externals,
// then undefined externals (including commons). Derive every range from
// the same two splits, including when the adjacent partitions are empty.
fn symbol_partitions(syms: &[Nlist64]) -> DysymtabCommand {
    let (local, external) = syms.split_at(syms.iter().position(Nlist64::is_ext).unwrap_or(syms.len()));
    let undefined = |sym: &Nlist64| sym.n_type_field() == N_UNDF;
    let (defined, unresolved) = external.split_at(external.iter().position(undefined).unwrap_or(external.len()));
    debug_assert!(external.iter().all(Nlist64::is_ext));
    debug_assert!(unresolved.iter().all(undefined));
    DysymtabCommand {
        cmd: LC_DYSYMTAB,
        cmdsize: DYSYMTAB_CMD_SIZE,
        ilocalsym: 0,
        nlocalsym: local.len() as u32,
        iextdefsym: local.len() as u32,
        nextdefsym: defined.len() as u32,
        iundefsym: (syms.len() - unresolved.len()) as u32,
        nundefsym: unresolved.len() as u32,
        ..bytemuck::Zeroable::zeroed()
    }
}

pub fn build_output(spec: OutputSpec<'_>) -> Result<Vec<u8>> {
    let OutputSpec {
        objects,
        arch,
        platform_version,
        placements,
        out,
        order,
        max_align,
        filesize,
        vmsize,
        syms,
        strtab,
    } = spec;
    // LC_LINKER_OPTION is the one input command worth carrying forward: it is
    // how `swiftc` names the runtime libraries a link needs.
    let mut linker_options: Vec<Vec<String>> = Vec::new();
    {
        let mut seen: rustc_hash::FxHashSet<Vec<String>> = Default::default();
        for obj in objects {
            for opt in &obj.linker_options {
                if seen.insert(opt.clone()) {
                    linker_options.push(opt.clone());
                }
            }
        }
    }
    let section_count = u32::try_from(out.len()).map_err(|e| int_context(e, "Mach-O -r section count exceeds u32"))?;
    let seg_cmd_size = arch.segment_command_size(section_count);
    let lo_size = linker_options.iter().try_fold(0u32, |total, option| {
        total.checked_add(linker_option_size(option)?).context("Mach-O -r linker-option commands exceed u32")
    })?;
    let data_in_code = data_in_code(objects, placements, out)?;
    let dic_cmd_size = if data_in_code.is_empty() { 0 } else { 16 };
    let hints = optimization_hints(objects, placements, out);
    let loh_cmd_size = if hints.is_empty() { 0 } else { 16 };
    let sizeofcmds =
        [seg_cmd_size, BUILD_VERSION_CMD_SIZE, SYMTAB_CMD_SIZE, DYSYMTAB_CMD_SIZE, lo_size, dic_cmd_size, loh_cmd_size]
            .into_iter()
            .try_fold(0u32, |total, size| {
                total.checked_add(size).context("Mach-O -r load-command region exceeds u32")
            })?;
    let linker_option_count = u32::try_from(linker_options.len())
        .map_err(|e| int_context(e, "Mach-O -r linker-option command count exceeds u32"))?;
    let ncmds = (4u32 + u32::from(dic_cmd_size != 0) + u32::from(loh_cmd_size != 0))
        .checked_add(linker_option_count)
        .context("Mach-O -r load-command count exceeds u32")?;

    let header_end = arch.header_size() + u64::from(sizeofcmds);
    let alignment = 1u64.checked_shl(max_align).context("Mach-O -r maximum alignment exponent is too large")?;
    let data_start = checked_align_up(header_end, alignment, "-r data start")?;
    for &i in order {
        let section = out
            .get_mut(i.index())
            .with_context(|| format!("Mach-O -r order references missing output section {}", i.index()))?;
        if !section.zerofill {
            let offset = data_start.checked_add(section.addr).context("Mach-O -r section file offset exceeds u64")?;
            section.offset = file_offset(offset)?;
        }
    }
    let mut cursor = data_start.checked_add(filesize).context("Mach-O -r section data end exceeds u64")?;
    cursor = checked_align_up(cursor, 8, "-r relocation table start")?;
    let mut reloff = vec![0u32; out.len()];
    let mut reloc_counts = vec![0u32; out.len()];
    for &i in order {
        let section = out
            .get(i.index())
            .with_context(|| format!("Mach-O -r order references missing output section {}", i.index()))?;
        if section.relocs.is_empty() {
            continue;
        }
        reloff[i.index()] = file_offset(cursor)?;
        let count = u32::try_from(section.relocs.len())
            .map_err(|error| int_context(error, "Mach-O -r section relocation count exceeds u32"))?;
        reloc_counts[i.index()] = count;
        cursor = cursor
            .checked_add(u64::from(count).checked_mul(8).context("Mach-O -r relocation table size exceeds u64")?)
            .context("Mach-O -r relocation tables exceed u64")?;
    }
    let dic_off = file_offset(cursor)?;
    cursor = cursor.checked_add(data_in_code.len() as u64).context("Mach-O -r data-in-code table exceeds u64")?;
    let loh_off = file_offset(cursor)?;
    cursor = cursor.checked_add(hints.len() as u64).context("Mach-O -r optimization hints exceed u64")?;
    let symoff = checked_align_up(cursor, 8, "-r symbol table start")?;
    let symbol_count = u32::try_from(syms.len()).map_err(|e| int_context(e, "Mach-O -r symbol count exceeds u32"))?;
    let dysymtab = symbol_partitions(syms);
    let symbol_bytes = u64::from(symbol_count) * (8 + arch.ptr_size());
    let stroff = symoff.checked_add(symbol_bytes).context("Mach-O -r string-table offset exceeds u64")?;
    let string_size =
        u32::try_from(strtab.bytes.len()).map_err(|e| int_context(e, "Mach-O -r string table exceeds 4 GiB"))?;
    let total = stroff.checked_add(u64::from(string_size)).context("Mach-O -r output size exceeds u64")?;
    let symoff = file_offset(symoff)?;
    let stroff = file_offset(stroff)?;

    let total = usize::try_from(total).map_err(|e| int_context(e, "Mach-O -r output exceeds addressable memory"))?;
    let mut buf = vec![0u8; total];

    // Header. MH_SUBSECTIONS_VIA_SYMBOLS is a promise about every byte of the
    // output, so it survives only if every input made it.
    let subsections = !objects.is_empty() && objects.iter().all(|o| o.flags & MH_SUBSECTIONS_VIA_SYMBOLS != 0);
    let header = MachHeader64 {
        magic: if arch.is_64() { MH_MAGIC_64 } else { bald_macho_types::MH_MAGIC },
        cputype: arch.cputype(),
        // Preserved: arm64e is another pointer ABI, told apart only here. As
        // a final link infers it, any arm64e (or x86_64h) input decides it.
        cpusubtype: (objects.iter().find(|o| {
            matches!(
                (o.cputype, o.cpusubtype & 0xff_ffff),
                (CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64E) | (CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_H)
            )
        }))
        .or(objects.first())
        .context("cannot build Mach-O -r output without an input object")?
        .cpusubtype,
        filetype: MH_OBJECT,
        ncmds,
        sizeofcmds,
        flags: if subsections { MH_SUBSECTIONS_VIA_SYMBOLS } else { 0 },
        reserved: 0,
    };
    let mut off = 0usize;
    bald_macho_core::put(&mut buf, &mut off, &bytemuck::bytes_of(&header)[..arch.header_size() as usize]);

    // One anonymous LC_SEGMENT_64 holding every section, as an object file has.
    let seg = SegmentCommand64 {
        cmd: LC_SEGMENT_64,
        cmdsize: seg_cmd_size,
        segname: [0u8; 16],
        vmaddr: 0,
        vmsize,
        fileoff: data_start,
        filesize,
        maxprot: VM_PROT_READ | VM_PROT_WRITE | VM_PROT_EXECUTE,
        initprot: VM_PROT_READ | VM_PROT_WRITE | VM_PROT_EXECUTE,
        nsects: section_count,
        flags: 0,
    };
    if arch.is_64() {
        bald_macho_core::put(&mut buf, &mut off, bytemuck::bytes_of(&seg));
    } else {
        let seg = bald_macho_types::SegmentCommand {
            cmd: bald_macho_types::LC_SEGMENT,
            cmdsize: seg.cmdsize,
            segname: seg.segname,
            vmaddr: 0,
            vmsize: u32::try_from(seg.vmsize)?,
            fileoff: file_offset(seg.fileoff)?,
            filesize: file_offset(seg.filesize)?,
            maxprot: seg.maxprot,
            initprot: seg.initprot,
            nsects: seg.nsects,
            flags: seg.flags,
        };
        bald_macho_core::put(&mut buf, &mut off, bytemuck::bytes_of(&seg));
    }
    for &i in order {
        let s = out[i.index()].table_free();
        let sect = Section64 {
            sectname: to_name16(s.sectname()),
            segname: to_name16(s.segname()),
            addr: s.addr(),
            size: s.size(),
            offset: s.offset(),
            align: s.align_pow2(),
            reloff: reloff[i.index()],
            nreloc: reloc_counts[i.index()],
            flags: s.flags(),
            // Stubs and pointers already carry relocations. A partial
            // link omits the indirect symbol table and its slot indexes.
            reserved1: 0,
            reserved2: 0,
            reserved3: 0,
        };
        if arch.is_64() {
            bald_macho_core::put(&mut buf, &mut off, bytemuck::bytes_of(&sect));
        } else {
            let sect = bald_macho_types::Section {
                sectname: sect.sectname,
                segname: sect.segname,
                addr: u32::try_from(sect.addr)?,
                size: u32::try_from(sect.size)?,
                offset: sect.offset,
                align: sect.align,
                reloff: sect.reloff,
                nreloc: sect.nreloc,
                flags: sect.flags,
                reserved1: 0,
                reserved2: 0,
            };
            bald_macho_core::put(&mut buf, &mut off, bytemuck::bytes_of(&sect));
        }
    }

    let (platform, minos, sdk) = platform_version;
    let bv =
        BuildVersionCommand { cmd: LC_BUILD_VERSION, cmdsize: BUILD_VERSION_CMD_SIZE, platform, minos, sdk, ntools: 0 };
    bald_macho_core::put(&mut buf, &mut off, bytemuck::bytes_of(&bv));

    for opt in &linker_options {
        let cmdsize = linker_option_size(opt)?;
        bald_macho_core::put(&mut buf, &mut off, &LC_LINKER_OPTION.to_le_bytes());
        bald_macho_core::put(&mut buf, &mut off, &cmdsize.to_le_bytes());
        let option_count =
            u32::try_from(opt.len()).map_err(|e| int_context(e, "Mach-O -r linker-option count exceeds u32"))?;
        bald_macho_core::put(&mut buf, &mut off, &option_count.to_le_bytes());
        let start = off;
        for s in opt {
            bald_macho_core::put(&mut buf, &mut off, s.as_bytes());
            bald_macho_core::put(&mut buf, &mut off, &[0]);
        }
        off = start.checked_add(cmdsize as usize - 12).context("Mach-O -r linker-option output range exceeds usize")?;
    }

    let symtab = SymtabCommand {
        cmd: LC_SYMTAB,
        cmdsize: SYMTAB_CMD_SIZE,
        symoff,
        nsyms: symbol_count,
        stroff,
        strsize: string_size,
    };
    bald_macho_core::put(&mut buf, &mut off, bytemuck::bytes_of(&symtab));
    bald_macho_core::put(&mut buf, &mut off, bytemuck::bytes_of(&dysymtab));
    if dic_cmd_size != 0 {
        for word in [bald_macho_types::LC_DATA_IN_CODE, 16, dic_off, data_in_code.len() as u32] {
            bald_macho_core::put(&mut buf, &mut off, &word.to_le_bytes());
        }
        let start = dic_off as usize;
        buf[start..start + data_in_code.len()].copy_from_slice(&data_in_code);
    }
    if loh_cmd_size != 0 {
        let size = hints.len() as u32;
        for word in [bald_macho_types::LC_LINKER_OPTIMIZATION_HINT, 16, loh_off, size] {
            bald_macho_core::put(&mut buf, &mut off, &word.to_le_bytes());
        }
        buf[loh_off as usize..loh_off as usize + hints.len()].copy_from_slice(&hints);
    }
    debug_assert_eq!(off, header_end as usize);

    // Contents, relocations, symbols, strings.
    for &i in order {
        let s = &out[i.index()];
        if !s.zerofill {
            let start = s.offset as usize;
            let end = start.checked_add(s.bytes.len()).context("Mach-O -r section output range exceeds usize")?;
            buf.get_mut(start..end)
                .context("Mach-O -r section output range exceeds the file")?
                .copy_from_slice(&s.bytes);
        }
        // Written outside the zerofill check: a zerofill section holds no
        // bytes but its `nreloc`/`reloff` were still counted above, so
        // skipping it here would leave a header pointing at zeros.
        if !s.relocs.is_empty() {
            let start = reloff[i.index()] as usize;
            let bytes: &[u8] = bytemuck::cast_slice(&s.relocs);
            let end = start.checked_add(bytes.len()).context("Mach-O -r relocation output range exceeds usize")?;
            buf.get_mut(start..end)
                .context("Mach-O -r relocation output range exceeds the file")?
                .copy_from_slice(bytes);
        }
    }
    let symbol_output = &mut buf[symoff as usize..stroff as usize];
    if arch.is_64() {
        symbol_output.copy_from_slice(bytemuck::cast_slice(syms));
    } else {
        for (slot, symbol) in symbol_output.as_chunks_mut::<12>().0.iter_mut().zip(syms) {
            u32::try_from(symbol.n_value).map_err(|e| int_context(e, "Mach-O -r symbol value exceeds 32 bits"))?;
            slot.copy_from_slice(bytemuck::bytes_of(&bald_macho_types::Nlist::from(symbol)));
        }
    }
    let string_start = stroff as usize;
    let string_end =
        string_start.checked_add(strtab.bytes.len()).context("Mach-O -r string output range exceeds usize")?;
    buf.get_mut(string_start..string_end)
        .context("Mach-O -r string output range exceeds the file")?
        .copy_from_slice(&strtab.bytes);

    Ok(buf)
}

/// The inputs' linker optimization hints, their addresses moved to where
/// their sections went, for the final link to apply as ld64's `-r` keeps
/// them. A hint naming a dropped section's instruction is dropped.
fn optimization_hints(
    objects: &[MachoObject<'_>],
    placements: &bald_macho_core::MachoPlacements,
    out: &[OutSect],
) -> Vec<u8> {
    let mut bytes = Vec::new();
    for (oi, object) in objects.iter().enumerate() {
        let moved = |address: u64| {
            let (si, section) = (object.sections.iter().enumerate())
                .find(|(_, section)| address >= section.addr && address - section.addr < section.size)?;
            let place = placements.get(bald_macho_ids::AtomId::from_indices_unchecked(oi, si))?;
            out[place.out_sec.index()].addr.checked_add(place.offset)?.checked_add(address - section.addr)
        };
        for hint in &object.optimization_hints {
            // ADRP_ADD_LDR, ADRP_LDR_GOT_LDR, ADRP_ADD_STR and ADRP_LDR_GOT_STR
            // name three instructions; the others two.
            let count = if matches!(hint.kind, 3..=6) { 3 } else { 2 };
            let Some(args) = hint.args[..count].iter().map(|&address| moved(address)).collect::<Option<Vec<u64>>>()
            else {
                continue;
            };
            bald_binary_write::write_uleb128(&mut bytes, u64::from(hint.kind));
            bald_binary_write::write_uleb128(&mut bytes, count as u64);
            args.into_iter().for_each(|address| bald_binary_write::write_uleb128(&mut bytes, address));
        }
    }
    bytes.resize(bytes.len().next_multiple_of(8), 0);
    bytes
}

// MH_OBJECT data-in-code offsets live in the object's section-address space,
// as they do in clang objects, rather than the final image's file-offset space.
fn data_in_code(
    objects: &[MachoObject<'_>],
    placements: &bald_macho_core::MachoPlacements,
    out: &[OutSect],
) -> Result<Vec<u8>> {
    let mut entries = Vec::new();
    for (oi, object) in objects.iter().enumerate() {
        for (address, length, kind) in object.data_in_code() {
            let address = u64::from(address);
            let Some((si, section)) = object
                .sections
                .iter()
                .enumerate()
                .find(|(_, section)| address >= section.addr && address - section.addr < section.size)
            else {
                continue;
            };
            let Some(place) = placements.get(bald_macho_ids::AtomId::from_indices_unchecked(oi, si)) else {
                continue;
            };
            anyhow::ensure!(
                u64::from(length) <= section.size - (address - section.addr),
                "Mach-O data-in-code entry extends past its section"
            );
            let offset = out[place.out_sec.index()]
                .addr
                .checked_add(place.offset)
                .and_then(|base| base.checked_add(address - section.addr))
                .context("Mach-O -r data-in-code address overflows")?;
            entries.push((file_offset(offset)?, length, kind));
        }
    }
    entries.sort_unstable();
    let mut bytes = Vec::with_capacity(entries.len() * 8);
    for (address, length, kind) in entries {
        bytes.extend_from_slice(&u32::to_le_bytes(address));
        bytes.extend_from_slice(&u16::to_le_bytes(length));
        bytes.extend_from_slice(&u16::to_le_bytes(kind));
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    include!("../tests/partial/headers.rs");

    #[test]
    fn symbol_ranges_include_commons_in_undefined() {
        use bald_macho_types::{N_EXT, N_SECT};
        let sym = |n_type, n_value| Nlist64 { n_type, n_value, ..bytemuck::Zeroable::zeroed() };
        let table = [sym(N_SECT, 0), sym(N_EXT | N_SECT, 0), sym(N_EXT | N_UNDF, 9), sym(N_EXT | N_UNDF, 0)];
        for (rows, counts) in [
            (&table[..], (1, 1, 2)),
            (&table[2..], (0, 0, 2)),
            (&table[..1], (1, 0, 0)),
            (&table[1..2], (0, 1, 0)),
            (&table[..0], (0, 0, 0)),
        ] {
            let cmd = symbol_partitions(rows);
            assert_eq!((cmd.nlocalsym, cmd.nextdefsym, cmd.nundefsym), counts);
            assert_eq!((cmd.ilocalsym, cmd.iextdefsym, cmd.iundefsym), (0, counts.0, counts.0 + counts.1));
        }
    }

    #[test]
    fn relocatable_string_table_interns_without_duplicate_bytes() {
        let mut strings = Strtab::new();
        assert_eq!(strings.intern(b"alpha").unwrap(), 1);
        assert_eq!(strings.intern(b"beta").unwrap(), 7);
        assert_eq!(strings.intern(b"alpha").unwrap(), 1);
        assert_eq!(&strings.bytes, b"\0alpha\0beta\0");
    }

    #[test]
    fn colliding_string_spans_survive_growth_and_preserve_binary_names() {
        let mut strings = Strtab::new();
        let mut expected = vec![0];
        let mut names = Vec::new();
        let mut offsets = Vec::new();
        for i in 0..512u16 {
            let mut name = vec![0xff, 0];
            name.extend_from_slice(&i.to_le_bytes());
            name.resize(5 + usize::from(i % 61), b'x');
            let offset = expected.len() as u32;
            assert_eq!(strings.intern_hashed(&name, 7).unwrap(), offset);
            expected.extend_from_slice(&name);
            expected.push(0);
            names.push(name);
            offsets.push(offset);
        }
        for (name, &offset) in names.iter().zip(&offsets).rev() {
            assert_eq!(strings.intern_hashed(name, 7).unwrap(), offset);
        }
        assert_eq!(strings.bytes, expected);
        assert_eq!(strings.map.len(), names.len());
    }

    #[test]
    fn relocatable_command_sizes_are_checked() {
        assert_eq!(linker_option_size(&["-lswiftCore".into()]).unwrap(), 24);
    }
}
