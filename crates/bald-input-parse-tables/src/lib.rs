//! The tables of one ELF object: its headers, sections, symbols and names.
//! Everything is checked here once, so later stages can index without checks.
use anyhow::Result;
use bald_elf_abi::{Ehdr, Shdr, Sym};
use bald_elf_string_table::validate_elf_string_table;
use bald_elf_types::{
    Arch, ET_REL, SHF_COMPRESSED, SHN_LORESERVE, SHN_UNDEF, SHN_XINDEX, SHT_AARCH64_ATTRIBUTES, SHT_CREL, SHT_GROUP,
    SHT_LLVM_CALL_GRAPH_PROFILE, SHT_LLVM_DEPENDENT_LIBRARIES, SHT_NOBITS, SHT_NULL, SHT_REL, SHT_RELA, SHT_STRTAB,
    SHT_SYMTAB, SHT_SYMTAB_SHNDX,
};
use bald_elf64_view::Elf64View;
use bald_error::implementation::{anyhow_context_message as context_error, message as msg};
use bald_input_decompress::section_data;
use bald_input_elf32 as elf32;
use bald_input_facts::symbol_features::SymbolFeatures;
use bald_input_policy::names_merge_bytes;
use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, SectionId, SectionNameLength, aligned_slice};
use bald_performance_policy::input::PRODUCTION;
use rayon::iter::ParallelIterator;
use std::mem::size_of;
use std::num::NonZeroU32;

mod normalize;

/// Which malformed sections to repair or refuse.
#[derive(Clone, Copy)]
pub struct Policy {
    pub lld: bool,
    /// Stop at a section with GCC's intermediate representation.
    pub probe_lto: bool,
}
#[inline]
pub fn name_at(strtab: &[u8], offset: u32) -> &[u8] {
    strtab.get(offset as usize..).unwrap_or(&[])
}
/// The file, its ELF header, section headers and section names.
#[derive(Clone, Copy)]
pub struct Headers<'link> {
    pub data: &'link [u8],
    pub ehdr: &'link Ehdr,
    pub sections: &'link [Shdr],
    pub shstrtab: &'link [u8],
}
/// What the walk over the section headers finds.
pub struct SectionScan<'link> {
    pub symtab: Option<usize>,
    /// The table of extended section indices and the section it links to.
    pub shndx_ext: Option<(usize, usize)>,
    pub groups: Vec<SectionId>,
    pub relocation_tables: usize,
    pub has_crel: bool,
    pub has_rewrites: bool,
    pub has_lto: bool,
    pub may_have_gnu_warning: bool,
    pub section_features: bald_section_class::features::SectionFeatures,
    pub name_facts: bald_section_class::features::NameFacts,
    pub has_deplibs: bool,
    pub attributes_section: Option<NonZeroU32>,
    /// Each section's name length, measured while this walk had the name in
    /// cache (`LAZY` for types whose names are read only on demand).
    pub names: bald_input_section_classify::MeasuredNames<'link>,
}
/// The symbols with their names and extended section indices.
#[derive(Clone, Copy)]
pub struct SymbolTables<'link> {
    pub symbols: &'link [Sym],
    pub strtab: &'link [u8],
    pub shndx_ext: &'link [u32],
    pub first_global: usize,
    pub symbol_features: SymbolFeatures,
    pub has_merge_symbol: bool,
    pub has_large_common: bool,
    /// lld dropped a reference's `@@V` suffix, so names no longer match a
    /// scan of the raw symbol table.
    pub renamed_references: bool,
    /// A global may contain a version suffix, including before LLD renaming.
    pub versioned_globals: bool,
}
fn advise_heap(storage: &LinkStorage, bytes: usize, sections: usize) {
    if storage.is_one_shot() && (bytes >= 16 << 20 || PRODUCTION.dense_sections(sections)) {
        bald_memory_advice::process_heap::advise();
    }
}
/// The object as a little-endian ELF64 image.
fn native_image<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &str,
    data: &'link [u8],
) -> Result<&'link [u8]> {
    if elf32::needs_transcoding(data) { elf32::transcode(par, storage, name, data) } else { Ok(data) }
}
#[inline(always)]
pub fn parse_headers<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &str,
    data: &'link [u8],
) -> Result<Headers<'link>> {
    let data = native_image(par, storage, name, data)?;
    bald_input_scan::validate_compact_object(name, data)?;
    let view = match Elf64View::parse(data) {
        Ok(view) => view,
        Err(bald_elf64_view::Error::UnsupportedClass(_)) | Err(bald_elf64_view::Error::UnsupportedEncoding(_)) => {
            return Err(bald_error::unsupported(format!("{name}: only 64-bit little-endian ELF is supported")));
        }
        Err(error) => return Err(msg(format!("{name}: {error}"))),
    };
    let ehdr: &Ehdr = &aligned_slice::<Ehdr>(storage, data, 0, 1, "ELF header")?[0];
    if ehdr.e_type != ET_REL {
        let e_type = ehdr.e_type;
        return Err(msg(format!("{name}: not a relocatable object file (e_type={e_type})")));
    }
    if ehdr.e_machine != 0 && Arch::from_machine(ehdr.e_machine).is_none() {
        let machine = ehdr.e_machine;
        return Err(bald_error::unsupported(format!(
            "{name}: unsupported machine {machine} (bald links {})",
            Arch::SUPPORTED_MACHINES
        )));
    }
    let shnum = view.section_count();
    advise_heap(storage, data.len(), shnum);
    let sections: &'link [Shdr] =
        aligned_slice::<Shdr>(storage, data, view.section_table_offset() as u64, shnum, "section headers")
            .map_err(|e| context_error(e, format!("{name}: bad section header table")))?;
    if ehdr.e_machine == 0
        && sections.iter().any(|s| s.sh_size != 0 && matches!(s.sh_type, SHT_REL | SHT_RELA | SHT_CREL))
    {
        return Err(msg(format!("{name}: EM_NONE object cannot contain relocations")));
    }
    let shstrtab = view.section_name_table();
    Ok(Headers { data, ehdr, sections, shstrtab })
}
/// How one walk over the section headers ended.
pub enum Walk<'link> {
    Object(SectionScan<'link>),
    /// The policy asks to stop at GCC's intermediate representation.
    Lto,
    /// Some alignment is not a power of two.
    Unaligned,
}
/// Scan the sections, after repairing their alignments if GNU ld would.
#[inline(always)]
pub fn scan_sections<'link>(
    storage: &'link LinkStorage,
    name: &str,
    headers: &mut Headers<'link>,
    policy: Policy,
) -> Result<Walk<'link>> {
    let walk = walk_sections(storage, name, *headers, policy)?;
    if !matches!(walk, Walk::Unaligned) {
        return Ok(walk);
    }
    headers.sections = normalize::normalize_section_alignments(storage, headers.sections);
    walk_sections(storage, name, *headers, policy)
}
impl SectionScan<'_> {
    /// Note what the name, type and flags of section `i` say. The result
    /// tells whether to stop for GCC's intermediate representation.
    #[inline(always)]
    fn note(&mut self, i: usize, shdr: &Shdr, nm: &[u8], probe_lto: bool) -> bool {
        if Self::ordinary(shdr, nm) {
            self.note_kind(i, shdr, nm);
            return false;
        }
        self.note_special(i, shdr, nm, probe_lto)
    }

    /// The common code, data, group and relocation names have no special
    /// meaning for the feature and LTO scans. In particular these prefixes
    /// rule out identifiers, .gnu.*, .note.* and .zdebug_*. The flags also
    /// rule out TLS, compression, exclusion and processor-specific features.
    /// Always observe the type, including SHT_GROUP and relocation counts.
    #[inline(always)]
    fn ordinary(shdr: &Shdr, nm: &[u8]) -> bool {
        const FLAGS: u64 = bald_elf_types::SHF_GROUP
            | bald_elf_types::SHF_INFO_LINK
            | bald_elf_types::SHF_ALLOC
            | bald_elf_types::SHF_EXECINSTR
            | bald_elf_types::SHF_WRITE
            | bald_elf_types::SHF_STRINGS
            | bald_elf_types::SHF_MERGE;
        shdr.sh_flags & !FLAGS == 0
            && nm.first() == Some(&b'.')
            && (matches!(nm.get(1), Some(b't' | b'r' | b'd' | b'c' | b'b')) || nm.starts_with(b".group"))
    }

    #[inline(never)]
    fn note_special(&mut self, i: usize, shdr: &Shdr, nm: &[u8], probe_lto: bool) -> bool {
        self.section_features.observe(shdr, nm);
        self.name_facts.observe(shdr, nm);
        if nm.get(1) == Some(&b'g') && self.note_gnu(shdr, nm, probe_lto) {
            return true;
        }
        self.has_rewrites |= shdr.sh_flags & SHF_COMPRESSED != 0 || nm.starts_with(b".zdebug_");
        self.note_kind(i, shdr, nm);
        false
    }
    #[inline(always)]
    fn note_kind(&mut self, i: usize, shdr: &Shdr, nm: &[u8]) {
        match shdr.sh_type {
            SHT_NULL | SHT_NOBITS => {}
            SHT_SYMTAB if self.symtab.is_none() => {
                self.symtab = Some(i);
                self.shndx_ext = self.shndx_ext.filter(|&(_, link)| link == i);
            }
            SHT_SYMTAB_SHNDX => {
                if bald_elf64_view::select_symtab_companion(
                    self.symtab,
                    self.shndx_ext.map(|(_, link)| link),
                    shdr.sh_link as usize,
                ) {
                    self.shndx_ext = Some((i, shdr.sh_link as usize));
                }
            }
            SHT_REL | SHT_RELA => self.relocation_tables += 1,
            SHT_CREL => {
                self.relocation_tables += 1;
                self.has_crel = true;
            }
            SHT_LLVM_CALL_GRAPH_PROFILE => self.section_features.note_cg_profile(),
            SHT_STRTAB if nm.starts_with(b".stabstr\0") => self.has_rewrites = true,
            SHT_LLVM_DEPENDENT_LIBRARIES => self.has_deplibs = true,
            SHT_AARCH64_ATTRIBUTES if self.attributes_section.is_none() => {
                self.attributes_section = NonZeroU32::new(i as u32);
            }
            SHT_GROUP => self.groups.push(SectionId::from_usize_unchecked(i)),
            _ => {}
        }
    }
    #[inline(always)]
    fn note_gnu(&mut self, shdr: &Shdr, nm: &[u8], probe_lto: bool) -> bool {
        let gcc_ir = nm.starts_with(b".gnu.lto_");
        if probe_lto && (gcc_ir || bald_input_scan::gcc_offload_options(nm)) {
            return true;
        }
        self.has_lto |= gcc_ir;
        let warning = nm.starts_with(b".gnu.warning\0") || nm.starts_with(b".gnu.warning.");
        self.may_have_gnu_warning |= warning;
        self.section_features = self.section_features.with_gnu_names(shdr, nm, warning);
        false
    }
}
/// Whether the file has every byte that the section stores there.
#[inline(always)]
fn stored_inside(data: &[u8], shdr: &Shdr) -> bool {
    matches!(shdr.sh_type, SHT_NULL | SHT_NOBITS)
        || bald_binary_read::slice_u64(data, shdr.sh_offset, shdr.sh_size).is_some()
}
#[cold]
#[inline(never)]
fn truncated_section(name: &str, i: usize, shdr: &Shdr, bytes: usize) -> anyhow::Error {
    let (off, size) = (shdr.sh_offset, shdr.sh_size);
    msg(format!("{name}: section {i} extends past the file (offset {off}, size {size}, file size {bytes})"))
}
#[inline(always)]
fn prefetch_name(headers: Headers<'_>, section: usize) {
    if let Some(ahead) = headers.sections.get(section)
        && let Some(byte) = headers.shstrtab.get(ahead.sh_name as usize)
    {
        bald_parallel_write::prefetch_read(byte);
    }
}
fn walk_sections<'link>(
    storage: &'link LinkStorage,
    name: &str,
    headers: Headers<'link>,
    policy: Policy,
) -> Result<Walk<'link>> {
    let mut scan = SectionScan {
        symtab: None,
        shndx_ext: None,
        groups: Vec::new(),
        relocation_tables: 0,
        has_crel: false,
        has_rewrites: false,
        has_lto: false,
        may_have_gnu_warning: false,
        section_features: Default::default(),
        name_facts: Default::default(),
        has_deplibs: false,
        attributes_section: None,
        names: Default::default(),
    };
    let name_lengths = storage.slice_zeroed::<SectionNameLength>(headers.sections.len());
    let mut names = bald_input_section_classify::NameScan::new(headers.sections, headers.shstrtab, name_lengths)?;
    for (i, shdr) in headers.sections.iter().enumerate() {
        prefetch_name(headers, i + 16);
        if !policy.lld && shdr.sh_addralign & shdr.sh_addralign.wrapping_sub(1) != 0 {
            return Ok(Walk::Unaligned);
        }
        if shdr.sh_name as usize >= headers.shstrtab.len()
            || shdr.sh_addralign > u64::from(u32::MAX)
            || shdr.sh_addralign & shdr.sh_addralign.wrapping_sub(1) != 0
        {
            return Err(bad_section_header(name, i, shdr, headers.shstrtab.len()));
        }
        let nm = name_at(headers.shstrtab, shdr.sh_name);
        names.measure_next()?;
        if scan.note(i, shdr, nm, policy.probe_lto) {
            return Ok(Walk::Lto);
        }
        if !stored_inside(headers.data, shdr) {
            return Err(truncated_section(name, i, shdr, headers.data.len()));
        }
    }
    scan.section_features.finish_names(scan.name_facts);
    scan.names = names.finish()?;
    Ok(Walk::Object(scan))
}
#[cold]
#[inline(never)]
fn bad_section_header(name: &str, i: usize, shdr: &Shdr, names: usize) -> anyhow::Error {
    let (offset, align) = (shdr.sh_name, shdr.sh_addralign);
    if offset as usize >= names {
        msg(format!("{name}: section {i} name offset {offset} is outside the section-name string table"))
    } else {
        msg(format!("{name}: section {i} alignment {align} is too large or not a power of two"))
    }
}
/// A single object's string table can be hundreds of megabytes.
const VERSION_SEARCH: usize = 4 * 1024 * 1024;
fn has_version(par: &bald_par::Par, names: &[u8]) -> bool {
    let found = |names: &[u8]| bald_byte_search::find(b'@', names).is_some();
    if names.len() <= VERSION_SEARCH { found(names) } else { par.chunks(names, VERSION_SEARCH).any(found) }
}
fn extended_indices<'link>(
    storage: &'link LinkStorage,
    name: &str,
    headers: Headers<'link>,
    table: &Shdr,
    symbols: usize,
) -> Result<&'link [u32]> {
    if table.sh_entsize != 4 || !table.sh_size.is_multiple_of(4) {
        return Err(msg(format!("{name}: invalid SHT_SYMTAB_SHNDX entry size or length")));
    }
    let count = (table.sh_size / 4) as usize;
    let indices = aligned_slice::<u32>(storage, headers.data, table.sh_offset, count, "extended section indices")
        .map_err(|e| context_error(e, format!("{name}: bad SHT_SYMTAB_SHNDX")))?;
    if indices.len() < symbols {
        return Err(msg(format!("{name}: SHT_SYMTAB_SHNDX shorter than the symbol table")));
    }
    Ok(indices)
}
#[inline(always)]
fn symbol_names<'link>(name: &str, headers: Headers<'link>, section: usize) -> Result<&'link [u8]> {
    let Some(header) = headers.sections.get(section) else {
        return Err(msg(format!("{name}: bad symbol-table string-table link")));
    };
    if header.sh_type != SHT_STRTAB {
        let sh_type = header.sh_type;
        return Err(msg(format!("{name}: symbol string table has type {sh_type} (expected SHT_STRTAB)")));
    }
    let names = section_data(headers.data, headers.sections, section, name)?;
    validate_elf_string_table(name, names, "symbol string table")
}
#[inline(always)]
pub fn symbol_tables<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &str,
    headers: Headers<'link>,
    scan: &SectionScan<'link>,
    lld: bool,
    prehashed_globals: Option<&[GsymMeta]>,
) -> Result<SymbolTables<'link>> {
    if lld {
        parse_symbol_tables::<true>(par, storage, name, headers, scan, prehashed_globals)
    } else {
        parse_symbol_tables::<false>(par, storage, name, headers, scan, prehashed_globals)
    }
}
/// The tables that a symbol refers to.
struct SymbolRules<'a> {
    first_global: usize,
    strtab: &'a [u8],
    shndx_ext: &'a [u32],
    sections: usize,
    machine: u16,
    /// Which sections are allocated SHF_MERGE, one bit each: reading a
    /// symbol's 64-byte section header to learn that missed the cache for
    /// most symbols of an object with many sections.
    merge_sections: &'a [u64],
}
/// What the symbols seen so far have in common.
#[derive(Default)]
struct SymbolFacts {
    features: SymbolFeatures,
    merge_symbol: bool,
    large_common: bool,
    lds: bool,
}
impl SymbolRules<'_> {
    #[inline(always)]
    fn check<const LLD: bool>(&self, name: &str, i: usize, symbol: &Sym, found: &mut SymbolFacts) -> Result<()> {
        if self.ordinary(i, symbol) {
            if symbol.st_shndx != SHN_UNDEF && !found.merge_symbol && symbol.sym_type() != bald_elf_types::STT_SECTION {
                found.merge_symbol = names_merge_bytes(self.merge_sections, symbol, None, self.strtab);
            }
            return Ok(());
        }
        self.check_special::<LLD>(name, i, symbol, found)
    }

    /// Small values with ordinary types, bindings and section indices
    /// contribute no feature bits. The name can still pin a merge section.
    #[inline(always)]
    fn ordinary(&self, i: usize, symbol: &Sym) -> bool {
        symbol.binding() < 3
            && symbol.sym_type() <= bald_elf_types::STT_FILE
            && symbol.st_value < bald_input_types::symbol_flags::SMALL_ADDRESS_LIMIT
            && symbol.st_shndx < SHN_LORESERVE
            && (symbol.st_shndx as usize) < self.sections
            && (symbol.st_name as usize) < self.strtab.len()
            && (i < self.first_global) == (symbol.binding() == bald_elf_types::STB_LOCAL)
    }

    #[inline(never)]
    fn check_special<const LLD: bool>(
        &self,
        name: &str,
        i: usize,
        symbol: &Sym,
        found: &mut SymbolFacts,
    ) -> Result<()> {
        if LLD {
            bald_input_policy::symbol(name, symbol)?;
        }
        found.features.observe(symbol);
        if self.misplaced::<LLD>(i, symbol)
            || symbol.st_name as usize >= self.strtab.len()
            || self.local_common(i, symbol)
            || self.outside(i, symbol)
        {
            return Err(self.error::<LLD>(name, i, symbol));
        }
        self.note(i, symbol, found);
        Ok(())
    }
    /// `sh_info` splits locals from the rest: GNU ld and lld refuse a
    /// local past it, lld also a global before it.
    #[inline(always)]
    fn misplaced<const LLD: bool>(&self, i: usize, symbol: &Sym) -> bool {
        let local = symbol.binding() == bald_elf_types::STB_LOCAL;
        i != 0 && (i >= self.first_global && local || LLD && i < self.first_global && !local)
    }
    #[inline(always)]
    fn large_common(&self, symbol: &Sym) -> bool {
        symbol.st_shndx == 0xff02 && self.machine == bald_elf_types::EM_X86_64
    }
    /// A common symbol is a tentative definition the link allocates once
    /// per name; a local one has no name to merge under and would get no
    /// storage at all (gold PR 18614).
    #[inline(always)]
    fn local_common(&self, i: usize, symbol: &Sym) -> bool {
        symbol.st_shndx >= SHN_LORESERVE
            && i != 0
            && symbol.binding() == bald_elf_types::STB_LOCAL
            && (symbol.st_shndx == bald_elf_types::SHN_COMMON || self.large_common(symbol))
    }
    /// Whether the symbol names a section that the object does not have.
    #[inline(always)]
    fn outside(&self, i: usize, symbol: &Sym) -> bool {
        if symbol.st_shndx == SHN_XINDEX {
            return self.shndx_ext.get(i).is_none_or(|&index| index as usize >= self.sections);
        }
        symbol.st_shndx < SHN_LORESERVE && symbol.st_shndx != SHN_UNDEF && symbol.st_shndx as usize >= self.sections
    }
    #[inline(always)]
    fn note(&self, i: usize, symbol: &Sym, found: &mut SymbolFacts) {
        if symbol.st_shndx >= SHN_LORESERVE {
            found.large_common |= self.large_common(symbol);
            found.lds |=
                symbol.st_shndx == bald_elf_amdgpu::SHN_AMDGPU_LDS && self.machine == bald_elf_types::EM_AMDGPU;
        }
        if !found.merge_symbol && symbol.sym_type() != bald_elf_types::STT_SECTION {
            found.merge_symbol = names_merge_bytes(self.merge_sections, symbol, self.shndx_ext.get(i), self.strtab);
        }
    }
    /// What `check` refuses, in the order of its tests.
    #[cold]
    #[inline(never)]
    fn error<const LLD: bool>(&self, name: &str, i: usize, symbol: &Sym) -> anyhow::Error {
        let first_global = self.first_global;
        if self.misplaced::<LLD>(i, symbol) {
            return msg(if i < first_global {
                format!("{name}: non-local symbol ({i}) found at index < .symtab's sh_info ({first_global})")
            } else {
                format!("{name}: .symtab local symbol at index {i} (>= sh_info of {first_global})")
            });
        }
        if symbol.st_name as usize >= self.strtab.len() {
            let offset = symbol.st_name;
            return msg(format!("{name}: symbol {i} name offset {offset} is outside its string table"));
        }
        if self.local_common(i, symbol) {
            let symbol_name = String::from_utf8_lossy(bald_input_name::c_str(self.strtab, symbol.st_name));
            return msg(format!(
                "{name}: local symbol `{symbol_name}' ({i}) is a common symbol: only global and weak \
                 symbols may be SHN_COMMON"
            ));
        }
        let st_shndx = symbol.st_shndx;
        let section_index = if st_shndx == SHN_XINDEX {
            self.shndx_ext.get(i).map(u32::to_string).unwrap_or_else(|| "<missing extended index>".to_owned())
        } else {
            st_shndx.to_string()
        };
        msg(format!("{name}: symbol {i} section index {section_index} exceeds {} sections", self.sections))
    }
}
/// `observe` saw large commons before they became SHN_COMMON.
fn observe_common(features: &mut SymbolFeatures, symbols: &[Sym]) {
    if let Some(symbol) = symbols.iter().find(|symbol| symbol.is_common()) {
        features.observe(symbol);
    }
}
fn parse_symbol_tables<'link, const LLD: bool>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &str,
    headers: Headers<'link>,
    scan: &SectionScan<'link>,
    prehashed_globals: Option<&[GsymMeta]>,
) -> Result<SymbolTables<'link>> {
    let mut symbols: &'link [Sym] = &[];
    let mut strtab: &'link [u8] = &[];
    let mut shndx_ext: &'link [u32] = &[];
    let mut first_global = 0usize;
    let mut found = SymbolFacts::default();
    if let Some(table) = scan.symtab {
        let shdr = &headers.sections[table];
        if shdr.sh_entsize != size_of::<Sym>() as u64 {
            let size = shdr.sh_entsize;
            return Err(msg(format!("{name}: invalid symbol table entry size {size} (expected {})", size_of::<Sym>())));
        }
        if !shdr.sh_size.is_multiple_of(size_of::<Sym>() as u64) {
            return Err(msg(format!("{name}: symbol table is not a whole number of entries")));
        }
        let count = (shdr.sh_size / size_of::<Sym>() as u64) as usize;
        symbols = aligned_slice::<Sym>(storage, headers.data, shdr.sh_offset, count, "symbol table")
            .map_err(|e| context_error(e, format!("{name}: bad symbol table")))?;
        first_global = shdr.sh_info as usize;
        if first_global > count {
            return Err(msg(format!("{name}: symbol table first-global index out of range")));
        }
        if let Some((table, _)) = scan.shndx_ext {
            shndx_ext = extended_indices(storage, name, headers, &headers.sections[table], symbols.len())?;
        }
        strtab = symbol_names(name, headers, shdr.sh_link as usize)?;
        let merge_sections = bald_input_policy::merge_section_bits(headers.sections);
        found.merge_symbol = merge_sections.is_empty();
        let rules = SymbolRules {
            first_global,
            strtab,
            shndx_ext,
            sections: headers.sections.len(),
            machine: headers.ehdr.e_machine,
            merge_sections: &merge_sections,
        };
        for (i, symbol) in symbols.iter().enumerate() {
            rules.check::<LLD>(name, i, symbol, &mut found)?;
        }
        // An empty bit set stood for "no merge section": no symbol names one.
        found.merge_symbol &= !merge_sections.is_empty();
    }
    if found.large_common {
        symbols = normalize::normalize_large_commons(storage, symbols);
        observe_common(&mut found.features, symbols);
    } else if found.lds {
        // Like LLD, emit LDS declarations as absolute even in partial
        // links. st_value is alignment. There is no .bss allocation.
        symbols =
            normalize::normalize_index(storage, symbols, bald_elf_amdgpu::SHN_AMDGPU_LDS, bald_elf_types::SHN_ABS);
    }
    let mut renamed_references = false;
    // The member scan records whether any global name holds `@`. Otherwise
    // search the string table once. LLD appends renamed references to it,
    // so their original spellings (and any `@`) remain in the table.
    let versioned_globals = match prehashed_globals {
        Some(rows) if !rows.is_empty() && rows.len() == symbols.len().saturating_sub(first_global) => {
            rows[0].flags & GsymMeta::MEMBER_NAMES_HOLD_AT != 0
        }
        _ => has_version(par, strtab),
    };
    if LLD && versioned_globals {
        let raw = strtab.len();
        (symbols, strtab) = normalize::lld_reference_names(storage, symbols, strtab);
        renamed_references = raw != strtab.len();
    }
    Ok(SymbolTables {
        has_large_common: found.large_common,
        symbols,
        strtab,
        shndx_ext,
        first_global,
        symbol_features: found.features,
        has_merge_symbol: found.merge_symbol,
        renamed_references,
        versioned_globals,
    })
}

#[cfg(test)]
mod tests;
