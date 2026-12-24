//! The section header table of a linked image, with the names it uses. The
//! table is built one row at a time, so that `verification/aeneas` can prove
//! what it says.
#![forbid(unsafe_code)]
use anyhow::Result;
use bald_error::implementation::{integer_context as int_context, literal};

use bald_elf_abi::{Shdr, Shdr32};
use bald_elf_types::{
    Arch, SHF_INFO_LINK, SHF_LINK_ORDER, SHN_LORESERVE, SHT_ANDROID_RELR, SHT_DYNAMIC, SHT_DYNSYM, SHT_FINI_ARRAY,
    SHT_GNU_HASH, SHT_GNU_VERDEF, SHT_GNU_VERNEED, SHT_GNU_VERSYM, SHT_HASH, SHT_INIT_ARRAY, SHT_PREINIT_ARRAY,
    SHT_REL, SHT_RELA, SHT_RELR, SHT_STRTAB, SHT_SYMTAB, SHT_SYMTAB_SHNDX,
};
use bald_layout_merge_types::{LinkOrderTarget, OutputSection, OutputSectionId};
use bald_layout_placement::{shdr_size, sym_size};
use bald_layout_types::OutputRelocationSection;
use bald_output_section_links::{SectionLinks, SectionNumbering, index_section_links};

#[derive(Clone, Copy)]
pub struct TailLayout<'a> {
    pub arch: Arch,
    pub lld: bool,
    pub dynamic_tables: Option<(OutputSectionId, OutputSectionId)>,
    pub plt_relocations: Option<(OutputSectionId, OutputSectionId)>,
    pub outsecs: &'a [OutputSection],
    pub order: &'a [OutputSectionId],
    pub emit_relocs: &'a [OutputRelocationSection],
    pub link_order_targets: &'a [LinkOrderTarget],
    pub verneed_count: usize,
    pub verdef_count: usize,
}

/// Where the static symbol table and its names lie.
#[derive(Clone, Copy)]
pub struct SymbolTables {
    pub symtab_off: u64,
    pub symtab_size: u64,
    pub strtab_off: u64,
    pub strtab_size: u64,
    pub first_global: u32,
}

/// `.symtab_shndx`: the true section index of each symbol whose `st_shndx`
/// says `SHN_XINDEX`, which a symbol table needs once the section count
/// reaches `SHN_LORESERVE`. It sits between `.strtab` and `.shstrtab`.
#[derive(Clone, Copy)]
pub struct ShndxTable {
    pub name: u32,
    pub offset: u64,
    pub size: u64,
}

impl ShndxTable {
    /// The table for `symbols` entries after a `.strtab` ending at
    /// `strtab_end`, when `section_names` gave it a name.
    pub fn after(name: Option<u32>, strtab_end: u64, symbols: u64) -> Option<Self> {
        name.map(|name| Self { name, offset: strtab_end.next_multiple_of(4), size: symbols * 4 })
    }

    pub fn end(self) -> u64 {
        self.offset + self.size
    }
}

/// A header plan borrows one complete section-name table.
#[cfg_attr(doctest, doc = include_str!("../tests/sections.md"))]
pub struct SectionHeaderPlan<'a> {
    shstrtab_off: u64,
    shoff: u64,
    no_shdrs: bool,
    shstrtab: &'a [u8],
    name_offsets: &'a [u32],
    /// `.symtab`'s and `.strtab`'s names, or `None` under `-s`, which
    /// leaves both headers out as GNU ld and lld do.
    symtab_name: Option<u32>,
    strtab_name: Option<u32>,
    symtab_shndx: Option<ShndxTable>,
    shstrtab_name: u32,
}

impl SectionHeaderPlan<'_> {
    #[inline]
    pub fn shoff(&self) -> u64 {
        self.shoff
    }

    #[inline]
    pub fn has_symtab_shndx(&self) -> bool {
        self.symtab_shndx.is_some()
    }
}

/// `.shstrtab`'s bytes and the offsets of the names the headers use.
pub struct SectionNames {
    bytes: Vec<u8>,
    offsets: Vec<u32>,
    symtab: Option<u32>,
    strtab: Option<u32>,
    symtab_shndx: Option<u32>,
    shstrtab: u32,
}

impl SectionNames {
    /// Borrow the name bytes and their offsets together, including the
    /// optional extended-index table selected for this header order.
    pub fn headers(&self, strtab_end: u64, symbols: u64, no_shdrs: bool) -> SectionHeaderPlan<'_> {
        let symtab_shndx = ShndxTable::after(self.symtab_shndx, strtab_end, symbols);
        let shstrtab_off = symtab_shndx.map_or(strtab_end, ShndxTable::end);
        SectionHeaderPlan {
            shstrtab_off,
            shoff: if no_shdrs { 0 } else { (shstrtab_off + self.bytes.len() as u64).next_multiple_of(8) },
            no_shdrs,
            shstrtab: &self.bytes,
            name_offsets: &self.offsets,
            symtab_name: self.symtab,
            strtab_name: self.strtab,
            symtab_shndx,
            shstrtab_name: self.shstrtab,
        }
    }
}

/// Build `.shstrtab`: each output section's name in header order, then
/// `.symtab` and `.strtab` when `symbol_tables` (and `.symtab_shndx` when
/// a section index reaches `SHN_LORESERVE`), then `.shstrtab`.
pub fn section_names(outsecs: &[OutputSection], order: &[OutputSectionId], symbol_tables: bool) -> SectionNames {
    let mut bytes = vec![0];
    let mut offsets = Vec::with_capacity(outsecs.len());
    for &i in order {
        let section = &outsecs[i.index()];
        offsets.push(add_name(&mut bytes, &section.name));
    }
    let symtab = add_if(symbol_tables, &mut bytes, b".symtab");
    let strtab = add_if(symbol_tables, &mut bytes, b".strtab");
    let extended = symbol_tables && order.len() >= usize::from(SHN_LORESERVE);
    let symtab_shndx = add_if(extended, &mut bytes, b".symtab_shndx");
    let shstrtab = add_name(&mut bytes, b".shstrtab");
    SectionNames { bytes, offsets, symtab, strtab, symtab_shndx, shstrtab }
}

/// Add a name with its terminator, and return its offset.
fn add_name(bytes: &mut Vec<u8>, name: &[u8]) -> u32 {
    let at = bytes.len() as u32;
    bytes.extend_from_slice(name);
    bytes.push(0);
    at
}

/// Add a name if the table needs it.
fn add_if(needed: bool, bytes: &mut Vec<u8>, name: &[u8]) -> Option<u32> {
    if needed { Some(add_name(bytes, name)) } else { None }
}

impl SectionHeaderPlan<'_> {
    /// How many headers there are for `outputs` sections.
    pub fn count(&self, outputs: usize) -> u64 {
        if self.no_shdrs {
            return 0;
        }
        outputs as u64 + if self.symtab_name.is_some() { 4 } else { 2 } + u64::from(self.symtab_shndx.is_some())
    }

    /// The size of a file whose symbol tables start at `symtab_off`.
    pub fn file_size(&self, arch: Arch, symtab_off: u64, outputs: usize) -> u64 {
        if self.no_shdrs { symtab_off } else { self.shoff + self.count(outputs) * shdr_size(arch) }
    }

    #[inline]
    pub fn no_shdrs(&self) -> bool {
        self.no_shdrs
    }

    #[inline]
    pub fn shstrtab_off(&self) -> u64 {
        self.shstrtab_off
    }

    #[inline]
    pub fn symtab_shndx(&self) -> Option<ShndxTable> {
        self.symtab_shndx
    }
}

/// Write the section names and the header table, whose offsets are in the
/// file, into the part of the file that starts at `base`. Records are
/// little-endian.
pub fn write(
    tail: &mut [u8],
    base: u64,
    layout: &TailLayout<'_>,
    plan: &SectionHeaderPlan<'_>,
    tables: SymbolTables,
) -> Result<()> {
    let shdrs = headers(layout, plan, tables)?;
    let names_end = plan.shstrtab_off.saturating_add(plan.shstrtab.len() as u64);
    if names_end > plan.shoff {
        return Err(literal("section-name table overlaps the section-header table"));
    }
    put(tail, base, plan.shstrtab_off, plan.shstrtab, "section-name table lies outside the tail buffer")?;
    // Alignment pad up to the section header table (<= 7 bytes).
    let Some(padding) = region(tail, base, names_end, plan.shoff - names_end) else {
        return Err(literal("section-header padding lies outside the tail buffer"));
    };
    padding.fill(0);
    const OUTSIDE: &str = "section-header table lies outside the tail buffer";
    if layout.arch.is_32bit() {
        return put_narrow(tail, base, plan.shoff, &shdrs, OUTSIDE);
    }
    put(tail, base, plan.shoff, shdr_bytes(&shdrs), OUTSIDE)
}

/// `len` bytes from the file offset `at`, in the part of the file that starts at `base`.
fn region(tail: &mut [u8], base: u64, at: u64, len: u64) -> Option<&mut [u8]> {
    if at < base || len > tail.len() as u64 || at - base > tail.len() as u64 - len {
        return None;
    }
    let start = (at - base) as usize;
    tail.get_mut(start..start + len as usize)
}

fn put(tail: &mut [u8], base: u64, at: u64, bytes: &[u8], outside: &'static str) -> Result<()> {
    let Some(output) = region(tail, base, at, bytes.len() as u64) else {
        return Err(literal(outside));
    };
    output.copy_from_slice(bytes);
    Ok(())
}

fn put_narrow(tail: &mut [u8], base: u64, at: u64, shdrs: &[Shdr], outside: &'static str) -> Result<()> {
    let narrowed = shdrs.iter().map(Shdr32::try_from).collect::<Result<Vec<_>, _>>()?;
    put(tail, base, at, bytemuck::cast_slice(&narrowed), outside)
}

/// The native records are the bytes of a little-endian ELF64 file.
fn shdr_bytes(shdrs: &[Shdr]) -> &[u8] {
    bytemuck::cast_slice(shdrs)
}

const BLANK: Shdr = Shdr {
    sh_name: 0,
    sh_type: 0,
    sh_flags: 0,
    sh_addr: 0,
    sh_offset: 0,
    sh_size: 0,
    sh_link: 0,
    sh_info: 0,
    sh_addralign: 0,
    sh_entsize: 0,
};

/// The headers that dynamic sections refer to.
#[derive(Clone, Copy)]
struct DynamicLinks {
    numbering: SectionNumbering,
    dynsym: u32,
    dynstr: u32,
    plt_links: Option<(u32, u32)>,
    verneed_count: u32,
    verdef_count: u32,
}

/// The header table. Its first row is empty, apart from counts that do not fit the ELF header.
fn headers(layout: &TailLayout<'_>, plan: &SectionHeaderPlan<'_>, tables: SymbolTables) -> Result<Vec<Shdr>> {
    if plan.name_offsets.len() != layout.order.len() {
        return Err(literal("section-name offset count does not match output-section order"));
    }
    if !in_range(layout) {
        return Err(literal("output-section order contains an out-of-range index"));
    }
    let numbering = SectionNumbering::new(layout.order.len())?;
    let dynamic = dynamic_links(layout, numbering)?;
    // --emit-relocs sections point at the static symbol table and at the
    // section they describe, not at .dynsym like the loader's own.
    let links = index_section_links(
        layout.outsecs.len(),
        layout.order,
        numbering,
        layout.emit_relocs,
        layout.link_order_targets,
    );
    let mut shdrs: Vec<Shdr> = Vec::with_capacity(layout.order.len() + 5);
    shdrs.push(BLANK);
    push_outputs(&mut shdrs, layout, (dynamic, &links), plan.name_offsets);
    let names = (plan.symtab_name, plan.strtab_name, plan.symtab_shndx);
    push_tables(&mut shdrs, layout.arch, numbering, names, tables);
    shdrs.push(Shdr {
        sh_name: plan.shstrtab_name,
        sh_type: SHT_STRTAB,
        sh_offset: plan.shstrtab_off,
        sh_size: plan.shstrtab.len() as u64,
        sh_addralign: 1,
        ..BLANK
    });
    // Counts that do not fit the ELF header are in the first row.
    let section_count = shdrs.len();
    let section_name_index = section_count - 1;
    if section_count >= usize::from(SHN_LORESERVE) {
        shdrs[0].sh_size = section_count as u64;
    }
    if section_name_index >= usize::from(SHN_LORESERVE) {
        shdrs[0].sh_link =
            u32::try_from(section_name_index).map_err(|e| int_context(e, "section-name table index exceeds u32"))?;
    }
    Ok(shdrs)
}

fn push_outputs(
    shdrs: &mut Vec<Shdr>,
    layout: &TailLayout<'_>,
    (dynamic, links): (DynamicLinks, &[SectionLinks]),
    names: &[u32],
) {
    for (k, &sh_name) in names.iter().enumerate() {
        shdrs.push(output_row(layout, (dynamic, links), k, sh_name));
    }
}

/// The rows of `.symtab`, `.strtab` and `.symtab_shndx`.
fn push_tables(
    shdrs: &mut Vec<Shdr>,
    arch: Arch,
    numbering: SectionNumbering,
    (symtab_name, strtab_name, symtab_shndx): (Option<u32>, Option<u32>, Option<ShndxTable>),
    tables: SymbolTables,
) {
    if let Some(sh_name) = symtab_name {
        shdrs.push(Shdr {
            sh_name,
            sh_type: SHT_SYMTAB,
            sh_offset: tables.symtab_off,
            sh_size: tables.symtab_size,
            sh_link: numbering.strtab,
            sh_info: tables.first_global,
            sh_addralign: arch.word_size(),
            sh_entsize: sym_size(arch),
            ..BLANK
        });
    }
    if let Some(sh_name) = strtab_name {
        shdrs.push(Shdr {
            sh_name,
            sh_type: SHT_STRTAB,
            sh_offset: tables.strtab_off,
            sh_size: tables.strtab_size,
            sh_addralign: 1,
            ..BLANK
        });
    }
    if let Some(table) = symtab_shndx {
        shdrs.push(Shdr {
            sh_name: table.name,
            sh_type: SHT_SYMTAB_SHNDX,
            sh_offset: table.offset,
            sh_size: table.size,
            sh_link: numbering.symtab,
            sh_addralign: 4,
            sh_entsize: 4,
            ..BLANK
        });
    }
}

fn in_range(layout: &TailLayout<'_>) -> bool {
    for section in layout.order {
        if section.index() >= layout.outsecs.len() {
            return false;
        }
    }
    true
}

fn dynamic_links(layout: &TailLayout<'_>, numbering: SectionNumbering) -> Result<DynamicLinks> {
    // Section metadata readers (readelf, gdb) expect: dynsym/rela link
    // to their string/symbol tables with the right entry sizes.
    let (dynsym, dynstr) = match layout.dynamic_tables {
        Some((symbols, strings)) => (table_index(layout, numbering, symbols), table_index(layout, numbering, strings)),
        None => (named(layout, numbering, b".dynsym"), named(layout, numbering, b".dynstr")),
    };
    Ok(DynamicLinks {
        numbering,
        dynsym,
        dynstr,
        plt_links: layout.plt_relocations.map(|(relocations, target)| {
            (table_index(layout, numbering, relocations), table_index(layout, numbering, target))
        }),
        verneed_count: u32::try_from(layout.verneed_count)
            .map_err(|e| int_context(e, "ELF version-need count exceeds u32"))?,
        verdef_count: u32::try_from(layout.verdef_count)
            .map_err(|e| int_context(e, "ELF version-definition count exceeds u32"))?,
    })
}

/// The header of the output section at position `k`.
fn output_row(
    layout: &TailLayout<'_>,
    (dynamic, links): (DynamicLinks, &[SectionLinks]),
    k: usize,
    sh_name: u32,
) -> Shdr {
    let id = layout.order[k].index();
    let osec = &layout.outsecs[id];
    let links = match links.get(id) {
        Some(links) => *links,
        None => SectionLinks::default(),
    };
    if let Some(target) = links.relocation_target {
        return Shdr {
            sh_name,
            sh_type: if layout.arch.uses_rela() { SHT_RELA } else { SHT_REL },
            sh_flags: osec.flags,
            sh_addr: 0,
            sh_offset: osec.offset.get(),
            sh_size: osec.size,
            sh_link: dynamic.numbering.symtab,
            sh_info: target,
            sh_addralign: osec.align,
            // i386 emits REL here, eight bytes an entry; RV32
            // Elf32_Rela, twelve.
            sh_entsize: layout.arch.reloc_entry_size(),
        };
    }
    let (sh_link, sh_info, sh_entsize) = relations(layout, dynamic, k, osec);
    // SHF_LINK_ORDER survives into the output, pointing at the
    // output section this one describes — the header a reader
    // needs to know the two run in parallel.
    let (sh_flags, sh_link) = match links.order_target {
        Some(target) => (osec.flags | SHF_LINK_ORDER, target),
        None => (osec.flags, sh_link),
    };
    let sh_info = if osec.flags & 0x0100_0000 != 0 { u32::from(osec.mbind_node) } else { sh_info };
    let sh_flags =
        if sh_info != 0 && matches!(osec.sh_type, SHT_RELA | SHT_REL) { sh_flags | SHF_INFO_LINK } else { sh_flags };
    Shdr {
        sh_name,
        sh_type: osec.sh_type,
        sh_flags,
        sh_addr: osec.addr,
        sh_offset: osec.offset.get(),
        sh_size: osec.size,
        sh_link,
        sh_info,
        // LLD keeps the requested alignment after warning about an
        // unaligned script address; BFD reduces it to divide the VMA.
        sh_addralign: if layout.lld { osec.align.max(1) } else { (osec.align.max(1) | osec.addr).isolate_lowest_one() },
        sh_entsize,
    }
}

/// The sh_link, sh_info and sh_entsize that the type of a section asks for.
fn relations(layout: &TailLayout<'_>, dynamic: DynamicLinks, k: usize, osec: &OutputSection) -> (u32, u32, u64) {
    let DynamicLinks { numbering, dynsym, dynstr, plt_links, verneed_count, verdef_count } = dynamic;
    let word = layout.arch.word_size();
    match osec.sh_type {
        bald_elf_types::SHT_PROGBITS if osec.name.as_ref() == b".stab" => {
            let strings = layout.order.iter().position(|section| {
                let section = &layout.outsecs[*section];
                section.sh_type == SHT_STRTAB && section.name.as_ref() == b".stabstr"
            });
            strings.map_or((0, 0, osec.entsize), |index| (numbering.output(index), 0, 12))
        }
        SHT_DYNSYM => (dynstr, 1, sym_size(layout.arch)),
        // A 32-bit image's dynamic relocations are REL: eight
        // bytes, addend in the content.
        // The PLT's relocations name the GOT they patch, as ld's
        // and lld's do (`.plt` is that GOT on PPC).
        SHT_RELA | SHT_REL => (
            dynsym,
            match plt_links {
                Some((relocations, target)) if relocations == numbering.output(k) => target,
                _ => match osec.name.as_ref() {
                    b".rela.plt" | b".rel.plt" => match named(layout, numbering, b".got.plt") {
                        0 => named(layout, numbering, b".plt"),
                        got => got,
                    },
                    _ => 0,
                },
            },
            if osec.sh_type == SHT_RELA { layout.arch.reloc_entry_size() } else { 8 },
        ),
        // .relr.dyn: word-sized entries, no symbol table (relative
        // only). sh_entsize MUST be set — bfd (gdb/objdump/strip)
        // rejects the whole file as "not recognized" if a SHT_RELR
        // section has entsize 0, even though the kernel loads it fine.
        SHT_RELR | SHT_ANDROID_RELR | bald_aarch64_pauth::SHT_AARCH64_AUTH_RELR => (0, 0, word),
        bald_android_relocs::SHT_REL | bald_android_relocs::SHT_RELA if osec.backend_metadata.produced() => {
            (dynsym, 0, 1)
        }
        SHT_HASH => (dynsym, 0, layout.arch.sysv_hash_word()),
        // bfd: `arch_size == 64 ? 0 : 4`; lld writes 0.
        SHT_GNU_HASH => (dynsym, 0, if layout.lld || word == 8 { 0 } else { 4 }),
        SHT_DYNAMIC => (dynstr, 0, word * 2),
        SHT_GNU_VERSYM => (dynsym, 0, 2),
        // sh_info = number of Verneed entries.
        SHT_GNU_VERNEED => (dynstr, verneed_count, 0),
        // sh_info = number of Verdef entries.
        SHT_GNU_VERDEF => (dynstr, verdef_count, 0),
        // The arrays are tables of pointers, and ld says so:
        // an entry size of one word is what a reader uses to walk one.
        SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY => (0, 0, word),
        _ if osec.name.as_ref() == b".stab" && named(layout, numbering, b".stabstr") != 0 => {
            (named(layout, numbering, b".stabstr"), 0, 12)
        }
        _ => (0, u32::from(osec.mbind_node), osec.entsize),
    }
}

/// The header index of the first section with this name, or 0.
fn named(layout: &TailLayout<'_>, numbering: SectionNumbering, name: &[u8]) -> u32 {
    match layout.order.iter().position(|section| layout.outsecs[*section].name.as_ref() == name) {
        Some(position) => numbering.output(position),
        None => 0,
    }
}

/// The header index of an output section.
/// Backend IDs can remain private after a script absorbs their bytes.
/// Prefer identity; otherwise require containment in both file and virtual
/// address space so an overlapping VMA alone cannot select the host.
fn table_index(layout: &TailLayout<'_>, numbering: SectionNumbering, id: OutputSectionId) -> u32 {
    let host = layout.outsecs[id].combined_host().unwrap_or(id);
    let target = &layout.outsecs[host];
    layout
        .order
        .iter()
        .position(|&section| section == host)
        .or_else(|| {
            layout.order.iter().position(|&section| {
                let output = &layout.outsecs[section];
                target.size != 0
                    && (output.flags & bald_elf_types::SHF_ALLOC) == (target.flags & bald_elf_types::SHF_ALLOC)
                    && target.addr >= output.addr
                    && target.offset >= output.offset
                    && target.addr - output.addr == (target.offset - output.offset)
                    && (target.offset - output.offset) <= output.size.saturating_sub(target.size)
                    && target.size <= output.size
            })
        })
        .map_or(0, |position| numbering.output(position))
}

#[cfg(test)]
mod tests;
