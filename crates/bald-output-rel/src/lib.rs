//! -r/--relocatable output: merge the inputs into one ET_REL object.
//!
//! Sections are concatenated (binning ran with merging, .eh_frame
//! rebuilding, and common allocation disabled), relocations are kept and
//! rewritten — offsets rebased to the output section, symbol indices
//! remapped to the merged symbol table, section-symbol addends adjusted by
//! the input section's placement — and undefined symbols stay undefined for
//! the final link to resolve. COMDAT groups were already deduplicated, so
//! the surviving copy is emitted without its SHT_GROUP wrapper.
use anyhow::{Context, Result, bail};
use bald_elf_abi::{Ehdr, Ehdr32, Rela, Shdr, Shdr32, Sym32};
use bald_elf_arm::{EXIDX_CANTUNWIND, R_ARM_PREL31};
use bald_elf_types::{
    Arch, EI_OSABI, ELF_MAGIC, ELFCLASS32, ELFCLASS64, ELFDATA2LSB, ELFOSABI_GNU, ET_REL, EV_CURRENT, RelocFormat,
    SHF_EXECINSTR, SHF_GROUP, SHF_INFO_LINK, SHN_LORESERVE, SHN_XINDEX, SHT_GROUP, SHT_LLVM_CALL_GRAPH_PROFILE,
    SHT_PROGBITS, SHT_STRTAB, SHT_SYMTAB, SHT_SYMTAB_SHNDX,
};
use bald_error::implementation::{integer_context as integer, io_context_message as io_msg};
use bald_input_storage::LinkStorage;
use bald_input_types::FileRef;
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::{ehdr_size, shdr_size, sym_size};
use bald_layout_script_state::ScriptSymbols;
use bald_output_rel_copy::bounds::{add, align_up, byte_size, output_range};
use bald_output_rel_copy::image::Image;
use bald_output_rel_copy::tombstones::write as write_tombstones;
use bald_output_rel_metadata::finish_build_id_with_tables;
use bald_output_rel_plan::{RelPlan, plan as plan_relocatable};
use bald_output_rel_tables::{Encoding, OptionalSections, SectionNames, build_section_names};
use bald_resolve_types::Resolution;
use bytemuck::Zeroable;
use std::path::Path;
fn copy_output(out: &mut Image, offset: u64, bytes: &[u8], what: &str) -> Result<()> {
    let range = output_range(out.len(), offset, bytes.len(), what)?;
    out.copy::<true>(range, bytes);
    Ok(())
}
struct TableOffsets {
    symbols: u64,
    symbol_size: u64,
    strings: u64,
    section_names: u64,
    extended_indices: u64,
    extended_indices_size: u64,
    section_headers: u64,
    total: u64,
}
struct OutputLayout {
    names: SectionNames,
    crel: Vec<Vec<u8>>,
    payload: PayloadLayout,
    tables: TableOffsets,
    arch: Arch,
    section_count: usize,
    section_name_table_index: usize,
    needs_extended_indices: bool,
    /// GNU ld writes `.note.GNU-stack` only when an input had one.
    stack_note: bool,
}

impl OutputLayout {
    #[inline]
    fn encoding(&self, index: usize, section: &OutputSection) -> Encoding<'_> {
        Encoding::for_section(&self.crel, index, self.arch, section.sh_type)
    }
}

struct PayloadLayout {
    sections: Vec<u64>,
    /// One start per output section, followed by the end of the last table.
    relocations: Vec<u64>,
    symbol_table_index: u32,
    group_offsets: Vec<u64>,
    end: u64,
}

fn layout_payload(
    outsecs: &[OutputSection],
    plan: &mut RelPlan,
    arch: Arch,
    lld: bool,
    stack_note: bool,
    crel: &[Vec<u8>],
) -> Result<PayloadLayout> {
    if plan.n_content != outsecs.len() || plan.out_relas.len() != outsecs.len() {
        bail!(
            "relocatable payload plan has {} output sections, {} planned sections, and {} relocation lists",
            outsecs.len(),
            plan.n_content,
            plan.out_relas.len()
        );
    }
    let mut offset = ehdr_size(arch);
    let word = arch.word_size();
    let mut sections = vec![0; plan.n_content];
    for index in plan.file_order() {
        let section = &outsecs[index];
        if !section.is_nobits() {
            let align = bald_output_rel_compress::file_alignment(section.align, word, lld);
            offset = align_up(offset, align, "relocatable section")?;
        }
        sections[index] = offset;
        if !section.is_nobits() {
            offset = add(offset, section.size, "relocatable section layout")?;
        }
    }
    offset = align_up(offset, 8, "relocation table")?;
    let first_relocation_index = 1usize
        .checked_add(plan.n_groups)
        .and_then(|index| index.checked_add(plan.n_headers()))
        .and_then(|index| index.checked_add(usize::from(stack_note)))
        .and_then(|index| u32::try_from(index).ok())
        .context("first relocation-section index exceeds u32")?;
    // Only COMDAT groups need a mapping from content to relocation section indices.
    let mut indices = if plan.groups.is_empty() { Vec::new() } else { vec![None; plan.n_content] };
    let mut next = first_relocation_index;
    let mut relocations = Vec::with_capacity(plan.n_content + 1);
    for (index, (section, entries)) in outsecs.iter().zip(&plan.out_relas).enumerate() {
        relocations.push(offset);
        if entries.is_empty() {
            continue;
        }
        if !indices.is_empty() {
            indices[index] = Some(next);
        }
        next = next.checked_add(1).context("relocation-section index exceeds u32")?;
        let size = match Encoding::for_section(crel, index, arch, section.sh_type) {
            Encoding::Crel(bytes) => bytes.len() as u64,
            Encoding::Fixed(format) => byte_size(entries.len(), format as u64, "relocation table")?,
        };
        offset = add(offset, size, "relocation table layout")?;
    }
    relocations.push(offset);

    offset = align_up(offset, 4, "COMDAT group table")?;
    let mut group_offsets = Vec::with_capacity(plan.groups.len());
    for group in &mut plan.groups {
        for &index in &group.rela_members {
            let relocation_index =
                indices.get(index).with_context(|| format!("COMDAT group names missing output section {index}"))?;
            if let Some(relocation_index) = relocation_index {
                group.members.push(*relocation_index);
            }
        }
        group_offsets.push(offset);
        let group_size = add(4, byte_size(group.members.len(), 4, "COMDAT group table")?, "COMDAT group table size")?;
        offset = add(offset, group_size, "COMDAT group table layout")?;
    }
    Ok(PayloadLayout { sections, relocations, symbol_table_index: next, group_offsets, end: offset })
}

fn layout_output(
    outsecs: &[OutputSection],
    plan: &mut RelPlan,
    arch: Arch,
    lld: bool,
    stack_note: bool,
    crel: Vec<Vec<u8>>,
) -> Result<OutputLayout> {
    let needs_extended_indices = plan.sym_xindex.is_some();
    let optional =
        OptionalSections { stack_note, groups: !plan.groups.is_empty(), extended_indices: needs_extended_indices };
    let names = build_section_names(outsecs, &plan.out_relas, arch, optional, &crel)?;
    let payload = layout_payload(outsecs, plan, arch, lld, stack_note, &crel)?;

    let symbol_offset = align_up(payload.end, 8, "symbol table")?;
    let symbol_size = byte_size(plan.syms.len(), sym_size(arch), "symbol table")?;
    let string_offset = add(symbol_offset, symbol_size, "string-table offset")?;
    let section_name_offset = add(
        string_offset,
        u64::try_from(plan.strtab.len()).map_err(|e| integer(e, "string-table size exceeds u64"))?,
        "section-name table offset",
    )?;
    let section_names_end = add(
        section_name_offset,
        u64::try_from(names.table.len()).map_err(|e| integer(e, "section-name table size exceeds u64"))?,
        "section-name table layout",
    )?;
    let extended_index_offset = align_up(section_names_end, 4, "extended-index table")?;
    let extended_index_size =
        if needs_extended_indices { byte_size(plan.syms.len(), 4, "extended-index table")? } else { 0 };
    let section_header_offset = align_up(
        add(extended_index_offset, extended_index_size, "extended-index table layout")?,
        8,
        "section-header table",
    )?;
    // The relocation headers are followed by .symtab, .strtab, .shstrtab
    // and, when necessary, .symtab_shndx.
    let section_count = payload
        .symbol_table_index
        .checked_add(3 + u32::from(needs_extended_indices))
        .context("relocatable section count exceeds u32")? as usize;
    let section_name_table_index = payload.symbol_table_index as usize + 2;
    let total = add(
        section_header_offset,
        byte_size(section_count, shdr_size(arch), "section-header table")?,
        "relocatable output size",
    )?;
    usize::try_from(total).map_err(|e| integer(e, "relocatable output size exceeds usize"))?;

    Ok(OutputLayout {
        names,
        crel,
        payload,
        tables: TableOffsets {
            symbols: symbol_offset,
            symbol_size,
            strings: string_offset,
            section_names: section_name_offset,
            extended_indices: extended_index_offset,
            extended_indices_size: extended_index_size,
            section_headers: section_header_offset,
            total,
        },
        arch,
        section_count,
        section_name_table_index,
        needs_extended_indices,
        stack_note,
    })
}

/// Relocatable output path, ownership capability and prepared script data.
#[derive(Clone, Copy)]
pub struct RelocatableOutput<'a, 'cache> {
    pub alignment_padding: &'a [bald_elf_partial_align::Padding],
    pub entry: Option<(&'a [u8], bool)>,
    pub diagnostics: &'a bald_args_diagnostics::Diagnostics,
    pub cache: bald_input_cache_state::CacheRecorder<'cache>,
    pub stats: bool,
    pub compression_reuse: bool,
    pub path: &'a Path,
    pub output_machine: u16,
    pub osabi: u8,
    pub abi_version: u8,
    /// The requested ELFCOMPRESS_* type for a section, if compressed.
    pub compress: Option<&'a bald_output_rel_compress::Scheme<'a>>,
    pub transaction: &'a bald_output_io::OutputTransaction,
    /// Prepared values; this writer never reevaluates script expressions.
    pub script_data: &'a [bald_layout_script_types::ScriptWrite],
    pub script_symbols: Option<ScriptSymbols<'a>>,
    pub note_offsets: &'a [(bald_layout_merge_types::OutputSectionId, u64, u64)],
    pub symbols: bald_output_rel_metadata::SymbolOptions<'a>,
    pub deletions: &'a bald_layout_placement::Deletions,
    /// Whether to write `.note.GNU-stack` (GNU ld: when an input had one).
    pub stack_note: bool,
}

// Truncating a large output discards all its pages just before we need
// them again. Compare if there is substantial storage to reuse and it
// covers at least half the new size. Logical size alone counts holes.
#[cfg(target_os = "linux")]
fn substantial_reuse(size: u64, old_size: u64, blocks: u64) -> bool {
    const LARGE: u64 = 128 << 20;
    let stored = blocks.saturating_mul(512).min(old_size);
    size >= LARGE && stored >= LARGE && stored >= size.div_ceil(2)
}

fn compare_existing(file: &std::fs::File, size: u64, scripted: bool) -> bool {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt as _;
        // A script can leave large holes to clear in the new output.
        !scripted && file.metadata().is_ok_and(|old| substantial_reuse(size, old.len(), old.blocks()))
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (file, size, scripted);
        false
    }
}

fn create_output(
    output: &RelocatableOutput<'_, '_>,
    size: u64,
    scripted: bool,
    cached: bool,
) -> Result<(std::fs::File, Image)> {
    let (file, reused) = bald_output_io::open_regular_output(output.path, output.transaction)?;
    // The sparse writer compares each contribution and clears gaps. It
    // needs no cache and makes no assumptions about the previous bytes.
    let sparse = reused && (cached || compare_existing(&file, size, scripted));
    if reused && !sparse {
        file.set_len(0)?;
    }
    file.set_len(size)?;
    let map = unsafe { memmap2::MmapMut::map_mut(&file) }
        .map_err(|error| io_msg(error, format!("cannot mmap output file {}", output.path.display())))?;
    Ok((file, Image::new(map, sparse)))
}

const DEFER_REL_COUNT: usize = 65_536;

fn write_payload_tables<'a>(
    par: &bald_par::Par,
    plan: &'a RelPlan,
    layout: &OutputLayout,
    outsecs: &[OutputSection],
    out: &mut Image,
    defer: bool,
) -> Result<Vec<(usize, &'a [u8])>> {
    let mut pending = Vec::new();
    let mut tables = Vec::with_capacity(plan.out_relas.len() + plan.groups.len() + 4);
    let size = out.len();
    let range = |offset, bytes: &[u8], what| output_range(size, offset, bytes.len(), what);
    for (section_index, relocations) in plan.out_relas.iter().enumerate() {
        let offset = *layout
            .payload
            .relocations
            .get(section_index)
            .context("relocation table layout is missing an output section")?;
        match layout.encoding(section_index, &outsecs[section_index]) {
            Encoding::Crel(bytes) => tables.push((range(offset, bytes, "CREL relocation table")?, bytes)),
            Encoding::Fixed(RelocFormat::Rela64) => {
                let bytes: &[u8] = bytemuck::cast_slice(relocations);
                let range = range(offset, bytes, "relocation table")?;
                if defer && relocations.len() >= DEFER_REL_COUNT {
                    pending.push((range.start, bytes));
                } else {
                    tables.push((range, bytes));
                }
            }
            Encoding::Fixed(format) => {
                bald_output_rel_tables::write_relocations(par, out, offset, relocations, format)?
            }
        }
    }
    let mut groups = Vec::new();
    for group in &plan.groups {
        groups.extend_from_slice(&group.flags.to_le_bytes());
        groups.extend(group.members.iter().flat_map(|member| member.to_le_bytes()));
    }
    let mut rest = &groups[..];
    for (group, &offset) in plan.groups.iter().zip(&layout.payload.group_offsets) {
        let bytes = rest.split_off(..4 + 4 * group.members.len()).unwrap();
        tables.push((range(offset, bytes, "COMDAT group")?, bytes));
    }

    let narrowed: Vec<Sym32>;
    let symbols: &[u8] = if layout.arch.is_32bit() {
        narrowed = plan.syms.iter().map(Sym32::try_from).collect::<std::result::Result<_, _>>()?;
        bytemuck::cast_slice(&narrowed)
    } else {
        bytemuck::cast_slice(&plan.syms)
    };
    let extended_indices: &[u8] = bytemuck::cast_slice(plan.sym_xindex.as_deref().unwrap_or_default());
    for (offset, bytes, what) in [
        (layout.tables.symbols, symbols, "symbol table"),
        (layout.tables.strings, &plan.strtab, "symbol string table"),
        (layout.tables.section_names, &layout.names.table, "section-name string table"),
        (layout.tables.extended_indices, extended_indices, "extended-index table"),
    ] {
        tables.push((range(offset, bytes, what)?, bytes));
    }
    bald_output_rel_copy::copy_tables(par, out, tables);
    Ok(pending)
}

fn write_elf_header(
    layout: &OutputLayout,
    (output_machine, e_flags, osabi, abi_version): (u16, u32, u8, u8),
    out: &mut Image,
    entry: u64,
) -> Result<()> {
    let arch = layout.arch;
    let mut ident = [0u8; 16];
    ident[..4].copy_from_slice(&ELF_MAGIC);
    ident[4] = if arch.is_32bit() { ELFCLASS32 } else { ELFCLASS64 };
    ident[5] = ELFDATA2LSB;
    ident[6] = EV_CURRENT;
    ident[EI_OSABI] = osabi;
    ident[bald_elf_types::EI_ABIVERSION] = abi_version;
    let header = Ehdr {
        e_ident: ident,
        e_type: ET_REL,
        e_machine: output_machine,
        e_version: 1,
        e_entry: entry,
        e_phoff: 0,
        e_shoff: layout.tables.section_headers,
        e_flags,
        e_ehsize: ehdr_size(arch) as u16,
        e_phentsize: 0,
        e_phnum: 0,
        e_shentsize: shdr_size(arch) as u16,
        // Counts in the reserved range escape through section header zero.
        e_shnum: if layout.section_count >= SHN_LORESERVE as usize { 0 } else { layout.section_count as u16 },
        e_shstrndx: if layout.section_name_table_index >= SHN_LORESERVE as usize {
            SHN_XINDEX
        } else {
            layout.section_name_table_index as u16
        },
    };
    if arch.is_32bit() {
        let header = Ehdr32::try_from(&header)?;
        copy_output(out, 0, bytemuck::bytes_of(&header), "ELF header")
    } else {
        copy_output(out, 0, bytemuck::bytes_of(&header), "ELF header")
    }
}

fn primary_section_headers(lld: bool, plan: &RelPlan, bin: &Bin<'_>, layout: &OutputLayout) -> Result<Vec<Shdr>> {
    let outsecs = &bin.outsecs.secs;
    let symbol_table_index = layout.payload.symbol_table_index;
    let mut headers = Vec::with_capacity(layout.section_count);
    headers.push(Shdr::zeroed());
    for (group, &offset) in plan.groups.iter().zip(&layout.payload.group_offsets) {
        let group_size =
            add(4, byte_size(group.members.len(), 4, "COMDAT group section")?, "COMDAT group section size")?;
        headers.push(Shdr {
            sh_name: layout.names.group,
            sh_type: SHT_GROUP,
            sh_offset: offset,
            sh_size: group_size,
            sh_link: symbol_table_index,
            sh_info: group.sig_sym,
            sh_addralign: 4,
            sh_entsize: 4,
            ..Shdr::zeroed()
        });
    }
    let scripted = !bin.script_aux.order().is_empty();
    let count = if scripted { bin.script_aux.order().len() } else { outsecs.len() };
    for position in 0..count {
        let index = if scripted { bin.script_aux.order()[position].index() } else { position };
        let section = &outsecs[index];
        if plan.n_hidden != 0 && plan.shndx_of[index] == 0 {
            continue;
        }
        let name = layout.names.offsets.get(index).context("section-name layout is missing an output section")?.content;
        let offset = *layout.payload.sections.get(index).context("payload layout is missing an output section")?;
        let address = if lld { 0 } else { section.addr };
        let strings = if !lld && section.name.as_ref() == b".stab" {
            outsecs
                .iter()
                .enumerate()
                .find(|(_, section)| section.sh_type == SHT_STRTAB && section.name.as_ref() == b".stabstr")
                .map_or(0, |(index, _)| plan.shndx_of[index])
        } else {
            0
        };
        headers.push(Shdr {
            sh_name: name,
            sh_type: section.sh_type,
            sh_flags: section.flags & !SHF_GROUP | plan.group_flags[index],
            sh_addr: address,
            sh_offset: offset,
            sh_size: section.size,
            sh_link: strings,
            sh_info: u32::from(section.mbind_node),
            sh_addralign: (section.align.max(1) | address).isolate_lowest_one(),
            sh_entsize: if strings != 0 { 12 } else { section.entsize },
        });
    }
    headers.extend(layout.stack_note.then_some(Shdr {
        sh_name: layout.names.stack_note,
        sh_type: SHT_PROGBITS,
        sh_flags: if bin.stack_exec { SHF_EXECINSTR } else { 0 },
        sh_addralign: 1,
        ..Shdr::zeroed()
    }));
    Ok(headers)
}

fn append_relocation_headers(
    bin: &Bin<'_>,
    plan: &RelPlan,
    layout: &OutputLayout,
    headers: &mut Vec<Shdr>,
) -> Result<()> {
    let outsecs = &bin.outsecs.secs;
    let symbol_table_index = layout.payload.symbol_table_index;
    for (index, relocations) in plan.out_relas.iter().enumerate() {
        if relocations.is_empty() {
            continue;
        }
        let name =
            layout.names.offsets.get(index).context("relocation-name layout is missing an output section")?.relocation;
        let output_section = outsecs.get(index).context("relocation plan references a missing output section")?;
        let target_index = *plan.shndx_of.get(index).context("relocation plan is missing a target section index")?;
        let encoding = layout.encoding(index, output_section);
        let kind = encoding.section_type();
        let (align, width) = match encoding {
            Encoding::Crel(_) => (1, 1),
            Encoding::Fixed(format) => (layout.arch.word_size(), format as u64),
        };
        let offset = layout.payload.relocations[index];
        headers.push(Shdr {
            sh_name: name,
            sh_type: kind,
            // A COMDAT relocation section carries SHF_GROUP with its target.
            sh_flags: SHF_INFO_LINK | plan.group_flags[index],
            sh_addr: 0,
            sh_offset: offset,
            sh_size: layout.payload.relocations[index + 1] - offset,
            sh_link: symbol_table_index,
            sh_info: target_index,
            sh_addralign: align,
            sh_entsize: width,
        });
    }
    Ok(())
}

fn append_table_headers(plan: &RelPlan, layout: &OutputLayout, headers: &mut Vec<Shdr>) -> Result<()> {
    let arch = layout.arch;
    let symbol_table_index = layout.payload.symbol_table_index;
    headers.push(Shdr {
        sh_name: layout.names.symbols,
        sh_type: SHT_SYMTAB,
        sh_offset: layout.tables.symbols,
        sh_size: layout.tables.symbol_size,
        sh_link: symbol_table_index + 1,
        sh_info: plan.first_global,
        sh_addralign: arch.word_size(),
        sh_entsize: sym_size(arch),
        ..Shdr::zeroed()
    });
    headers.push(Shdr {
        sh_name: layout.names.strings,
        sh_type: SHT_STRTAB,
        sh_offset: layout.tables.strings,
        sh_size: u64::try_from(plan.strtab.len()).map_err(|e| integer(e, "string-table size exceeds u64"))?,
        sh_addralign: 1,
        ..Shdr::zeroed()
    });
    headers.push(Shdr {
        sh_name: layout.names.section_names,
        sh_type: SHT_STRTAB,
        sh_offset: layout.tables.section_names,
        sh_size: u64::try_from(layout.names.table.len())
            .map_err(|e| integer(e, "section-name table size exceeds u64"))?,
        sh_addralign: 1,
        ..Shdr::zeroed()
    });
    if layout.needs_extended_indices {
        headers.push(Shdr {
            sh_name: layout.names.extended_indices,
            sh_type: SHT_SYMTAB_SHNDX,
            sh_offset: layout.tables.extended_indices,
            sh_size: layout.tables.extended_indices_size,
            sh_link: symbol_table_index,
            sh_addralign: 4,
            sh_entsize: 4,
            ..Shdr::zeroed()
        });
    }
    Ok(())
}

fn write_section_headers(
    par: &bald_par::Par,
    bin: &Bin<'_>,
    plan: &RelPlan,
    layout: &OutputLayout,
    lld: bool,
    out: &mut Image,
) -> Result<()> {
    let mut headers = primary_section_headers(lld, plan, bin, layout)?;
    // Binning already selected the header target (the first linked
    // input in GNU mode). A mixed table's marker precedes its target.
    for link in &bin.link_order_targets {
        headers[plan.shndx_of[link.section.index()] as usize].sh_link = plan.shndx_of[link.target.index()];
    }
    append_relocation_headers(bin, plan, layout, &mut headers)?;
    append_table_headers(plan, layout, &mut headers)?;
    // Section header zero carries ELF values outside the reserved u16 range.
    if layout.section_count >= SHN_LORESERVE as usize {
        headers[0].sh_size = layout.section_count as u64;
    }
    if layout.section_name_table_index >= SHN_LORESERVE as usize {
        headers[0].sh_link = u32::try_from(layout.section_name_table_index)
            .map_err(|e| integer(e, "section-name table index exceeds u32"))?;
    }
    if headers.len() != layout.section_count {
        bail!("relocatable output planned {} section headers but built {}", layout.section_count, headers.len());
    }
    let narrowed: Vec<Shdr32>;
    let bytes: &[u8] = if layout.arch.is_32bit() {
        narrowed = headers.iter().map(Shdr32::try_from).collect::<std::result::Result<_, _>>()?;
        bytemuck::cast_slice(&narrowed)
    } else {
        bytemuck::cast_slice(&headers)
    };
    let range = output_range(out.len(), layout.tables.section_headers, bytes.len(), "section-header table")?;
    bald_output_rel_copy::copy_tables(par, out, vec![(range, bytes)]);
    Ok(())
}

fn clear_alignment_gaps(out: &mut Image, bin: &Bin<'_>, plan: &RelPlan, layout: &OutputLayout) -> Result<()> {
    if !out.sparse {
        return Ok(());
    }
    let mut spans = Vec::new();
    let mut add = |offset, size| -> Result<()> {
        spans.push(output_range(out.len(), offset, usize::try_from(size)?, "occupied partial output")?);
        Ok(())
    };
    let arch = layout.arch;
    add(0, ehdr_size(arch))?;
    for (section, &offset) in bin.outsecs.secs.iter().zip(&layout.payload.sections) {
        if !section.is_nobits() {
            add(offset, section.size)?;
        }
    }
    // Both tables are packed. Only the padding between them needs clearing.
    let relocations = &layout.payload.relocations;
    let start = relocations[0];
    add(start, relocations[plan.n_content] - start)?;
    if let Some(&start) = layout.payload.group_offsets.first() {
        add(start, layout.payload.end - start)?;
    }
    add(layout.tables.symbols, layout.tables.symbol_size)?;
    add(layout.tables.strings, plan.strtab.len() as u64)?;
    add(layout.tables.section_names, layout.names.table.len() as u64)?;
    add(layout.tables.extended_indices, layout.tables.extended_indices_size)?;
    add(layout.tables.section_headers, byte_size(layout.section_count, shdr_size(arch), "section headers")?)?;
    out.gaps(0..out.len(), spans)
}

/// Relocate the CANTUNWIND entries `bald_arm_exidx_relocatable` made room
/// for, returning each one's (table, offset) for its unwind word.
fn add_exidx_gaps(files: &[FileRef<'_>], bin: &Bin<'_>, plan: &mut RelPlan) -> Result<Vec<(usize, u64)>> {
    let gaps = bald_arm_exidx_relocatable::gaps(files, &bin.placements, &bin.outsecs.secs);
    gaps.iter()
        .map(|gap| {
            let at = bald_arm_exidx_relocatable::offset(files, &bin.placements, gap);
            let symbol = (plan.shndx_of.get(gap.text))
                .and_then(|index| index.checked_sub(plan.n_groups as u32))
                .filter(|&index| index != 0)
                .context(".ARM.exidx entry describes a hidden output section")?;
            let relocations = &mut plan.out_relas[gap.table];
            let position = relocations.partition_point(|r| r.r_offset <= at);
            let r_info = u64::from(symbol) << 32 | u64::from(R_ARM_PREL31);
            relocations.insert(position, Rela { r_offset: at, r_info, r_addend: i64::try_from(gap.offset)? });
            Ok((gap.table, at))
        })
        .collect()
}

#[expect(clippy::too_many_arguments, reason = "the link's `Par` joins the inputs it already took")]
pub fn write<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    output: RelocatableOutput<'_, '_>,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    bin: &Bin<'link>,
    arch: Arch,
    e_flags: u32,
) -> Result<()> {
    let cache = output.cache.read();
    let reuse = if cache.replan_allowed() && bald_output_rel_policy::cache_relocation_records(files) {
        bald_relink_reuse::Session::open_derived(cache, bald_relink_reuse::ReuseStore::ElfPartial)
    } else {
        None
    };
    let abi_version = output.abi_version;
    let (stats, output_machine, osabi) = (output.stats, output.output_machine, output.osabi);
    let compression_cache = (output.cache.read(), output.stats, output.compression_reuse);
    let alignment_padding = output.alignment_padding;
    let (symbols, mut options, deletions) = (output.script_symbols, output.symbols, output.deletions);
    options.elf32 = arch.is_32bit();
    // GNU ld silently uses a global named "start" when a partial link has no -e.
    let name = output.entry.map(|(name, _)| name).or_else(|| (!options.lld).then_some(b"start".as_slice()));
    let entry_id = name.and_then(|name| resolution.lookup_idx(name));
    let (mut plan, selected) = plan_relocatable(
        par,
        storage,
        files,
        resolution,
        bin,
        (symbols, entry_id),
        (options, alignment_padding, deletions),
        reuse.as_deref(),
    )?;
    let exidx_gaps = add_exidx_gaps(files, bin, &mut plan)?;
    let entry = match (selected, output.entry) {
        (Some((address, _)), Some((_, true))) => address | 1,
        // GNU's implicit `start` is ARM's internal value, Thumb bit clear;
        // armelf.em puts the bit back only for an entry the link names.
        (Some((address, st_info)), None)
            if matches!(arch, Arch::Arm | Arch::ArmBe) && st_info & 0xf == bald_elf_types::STT_FUNC =>
        {
            address & !1
        }
        (Some((address, _)), _) => address,
        (None, None) => 0,
        (None, Some((name, _))) => {
            bald_layout_assign_finish::missing_entry(name, true, options.lld, arch, &[], |what| {
                output
                    .diagnostics
                    .warn(format_args!("cannot find entry symbol {}; {what}", String::from_utf8_lossy(name)));
            })
        }
    };
    let crel = if options.lld && files.iter().any(|f| f.name_flags.crel()) {
        let mut enabled = vec![false; bin.outsecs.secs.len()];
        for (file, placements) in files.iter().zip(&bin.placements).filter(|(file, _)| file.name_flags.crel()) {
            for section in file.sections.iter().filter(|s| s.sh_type == bald_elf_types::SHT_CREL) {
                if let Some(index) = placements.get(section.sh_info as usize).and_then(|p| p.out_sec.output_section()) {
                    enabled[index.index()] = true;
                }
            }
        }
        plan.out_relas
            .iter()
            .zip(enabled)
            .map(
                |(records, enabled)| {
                    if enabled && !records.is_empty() {
                        bald_output_rel_tables::encode_crel(records)
                    } else {
                        Vec::new()
                    }
                },
            )
            .collect()
    } else {
        Vec::new()
    };
    let layout = layout_output(&bin.outsecs.secs, &mut plan, arch, options.lld, output.stack_note, crel)?;
    let recorder = output.compress.is_none().then_some(output.cache);
    let (data, compress, note_offsets) = (output.script_data, output.compress, output.note_offsets);
    let cached = output.compression_reuse && compress.is_none() && output.cache.read().loaded().is_some();
    let (mut file, mut output) = create_output(&output, layout.tables.total, !bin.script_plans.is_empty(), cached)?;
    let folios = output.fault_large_folios(compress.is_none().then_some(&file));
    // Hash native RELA tables in place before writing them at their final offsets.
    let defer = compress.is_some() && !arch.big_endian() && bald_output_rel_metadata::may_defer_tables(bin);
    // Before compression, the bytes and file offsets of a large debug
    // section bear little relation to those already on disk. Compare the
    // finished parts with the existing file once, at their final offsets.
    #[cfg(not(target_os = "linux"))]
    let existing = None;
    #[cfg(target_os = "linux")]
    let existing = if output.sparse
        && defer
        && let Some(scheme) = compress
        && bin.outsecs.secs.iter().any(|s| {
            s.size >= 64 << 20
                && s.sh_type == SHT_PROGBITS
                && s.flags & (bald_elf_types::SHF_COMPRESSED | bald_elf_types::SHF_ALLOC) == 0
                && scheme(&s.name).is_some()
        })
        && nix::sys::statfs::fstatfs(&file).is_ok_and(|fs| fs.filesystem_type() == nix::sys::statfs::EXT4_SUPER_MAGIC)
    {
        let deferred = plan
            .out_relas
            .iter()
            .enumerate()
            .filter(|(i, records)| {
                records.len() >= DEFER_REL_COUNT
                    && matches!(layout.encoding(*i, &bin.outsecs.secs[*i]), Encoding::Fixed(RelocFormat::Rela64))
            })
            .map(|(_, records)| std::mem::size_of_val(records.as_slice()))
            .sum();
        output.stage_compression(deferred)
    } else {
        None
    };
    clear_alignment_gaps(&mut output, bin, &plan, &layout)?;
    bald_output_rel_copy::copy(
        par,
        files,
        bin,
        &layout.payload.sections,
        recorder,
        (arch, options.lld, deletions),
        &mut output,
    )?;
    bald_elf_partial_align::fill(alignment_padding, arch, bin, &layout.payload.sections, &mut output)?;
    write_tombstones(&plan.tombstones, arch, &bin.outsecs.secs, &layout.payload.sections, &mut output)?;
    let cantunwind = if arch.big_endian() { EXIDX_CANTUNWIND.to_be_bytes() } else { EXIDX_CANTUNWIND.to_le_bytes() };
    for &(table, at) in &exidx_gaps {
        copy_output(&mut output, layout.payload.sections[table] + at + 4, &cantunwind, ".ARM.exidx entry")?;
    }
    if !options.lld {
        merge_sframe(bin, &mut plan, &layout, &mut output)?;
    }
    if !data.is_empty() || !bin.script_fills.is_empty() {
        bald_layout_script_output::apply_relocatable_bytes(
            &bin.outsecs.secs,
            (data, &bin.script_fills),
            &layout.payload.sections,
            arch.big_endian(),
            &mut output,
        )?;
    }
    // SH-4 is RELA in form, but its objects keep the addend in place like
    // REL and say 0 in the record, which is what GNU ld and mold write.
    let sh4 = arch.is_sh4();
    if !arch.uses_rela() || sh4 {
        bald_output_rel_addends::write_rel_addends(
            arch,
            options.lld,
            &bin.outsecs.secs,
            &plan.out_relas,
            |i| plan.shndx_of[i].checked_sub(plan.n_groups as u32),
            &layout.payload.sections,
            &mut output,
        )?;
    }
    if sh4 {
        plan.out_relas.iter_mut().flatten().for_each(|r| {
            r.r_addend = bald_elf_sh4::record_addend(r.rtype(), r.r_addend, r.r_addend);
        });
    }
    bald_output_rel_metadata::write(bin, &layout.payload.sections, note_offsets, arch, options.lld, &mut output)?;
    let pending = write_payload_tables(par, &plan, &layout, &bin.outsecs.secs, &mut output, defer)?;
    let osabi = if !options.lld
        && osabi == 0
        && (plan.syms.iter().any(|sym| {
            sym.sym_type() == bald_elf_types::STT_GNU_IFUNC || sym.binding() == bald_elf_types::STB_GNU_UNIQUE
        }) || bin.outsecs.secs.iter().enumerate().any(|(index, section)| {
            plan.shndx_of[index] != 0 && section.flags & bald_section_class::SHF_GNU_RETAIN != 0
        })) {
        ELFOSABI_GNU
    } else {
        osabi
    };
    write_elf_header(&layout, (output_machine, e_flags, osabi, abi_version), &mut output, entry)?;
    write_section_headers(par, bin, &plan, &layout, options.lld, &mut output)?;
    if arch.big_endian() {
        swap_tables(par, bin, &plan, &layout, &mut output)?;
    }
    drop(folios);
    finish_build_id_with_tables(par, bin, &layout.payload.sections, note_offsets, &mut output, &pending)?;
    if let Some(recorder) = recorder {
        bald_output_rel_metadata::record_build_id(recorder, bin, &layout.payload.sections, note_offsets)?;
    }
    if stats && cached {
        output.report();
    }
    let forked = bald_input_cache_io::output_digest::forked();
    if compress.is_none() && forked && !cfg!(any(target_os = "macos", windows)) {
        // The build waits for this link no longer than its release, and the
        // process's exit unmaps the view faster. Without a fork the link must
        // let go of the output itself: the kernel can count it as open for a
        // while after the exit, and the next link then cannot patch it. On
        // macOS the unmap moves the output's times, so it must precede their
        // record. On Windows the build could not open the output until then.
        std::mem::forget((output, plan));
    } else if let Some(image) = compress
        .map(|scheme| {
            bald_output_rel_compress::compact_mapped(
                par,
                output,
                scheme,
                compression_cache,
                options.lld,
                &pending,
                existing,
            )
        })
        .transpose()?
        .flatten()
    {
        use bald_output_rel_compress::Compressed;
        match image {
            Compressed::InPlace(size) => file.set_len(size as u64)?,
            Compressed::Owned(bytes) => {
                use std::io::{Seek, Write};
                file.set_len(bytes.len() as u64)?;
                file.seek(std::io::SeekFrom::Start(0))?;
                file.write_all(&bytes)?;
            }
        }
    }
    if let Some(reuse) = reuse {
        reuse.save();
        if stats {
            reuse.report();
        }
    }
    Ok(())
}

/// GNU ld merges `-r` inputs' `.sframe` tables into one (ld.lld knows no
/// SFrame and concatenates them, as the copy above did).
fn merge_sframe(bin: &Bin<'_>, plan: &mut RelPlan, layout: &OutputLayout, out: &mut Image) -> Result<()> {
    let Some(section) = bin.outsecs.by_name.get(&b".sframe"[..]).map(|id| id.index()) else {
        return Ok(());
    };
    let size = usize::try_from(bin.outsecs.secs[section].size)?;
    let range = output_range(out.len(), layout.payload.sections[section], size, ".sframe")?;
    let relocations = &mut plan.out_relas[section];
    let mut offsets: Vec<u64> = relocations.iter().map(|r| r.r_offset).collect();
    if bald_sframe::merge_relocatable_checked(&mut out[range], layout.arch.big_endian(), &mut offsets)? {
        for (relocation, offset) in relocations.iter_mut().zip(offsets) {
            relocation.r_offset = offset;
        }
    }
    Ok(())
}

/// Turn every table written above into a big-endian target's byte order;
/// the section contents were copied and relocated in it already.
fn swap_tables(
    par: &bald_par::Par,
    bin: &Bin<'_>,
    plan: &RelPlan,
    layout: &OutputLayout,
    out: &mut [u8],
) -> Result<()> {
    use bald_elf_byteorder::{Class, ELF32, ELF64, record_size, swap_records};
    let class = Class::of(layout.arch.is_32bit());
    let mut table = |offset: u64, count: usize, fields: bald_elf_byteorder::Fields| {
        let width = record_size(fields);
        output_range(out.len(), offset, count * width, "byte-swapped table")
            .map(|range| swap_records(par, &mut out[range], fields))
    };
    table(0, 1, class.ehdr)?;
    table(layout.tables.section_headers, layout.section_count, class.shdr)?;
    table(layout.tables.symbols, plan.syms.len(), class.sym)?;
    for (section, relocations) in plan.out_relas.iter().enumerate() {
        let relocation = match layout.encoding(section, &bin.outsecs.secs[section]) {
            Encoding::Crel(_) => continue,
            Encoding::Fixed(RelocFormat::Rel32) => ELF32.rel,
            Encoding::Fixed(RelocFormat::Rela32) => ELF32.rela,
            Encoding::Fixed(RelocFormat::Rel64) => ELF64.rel,
            Encoding::Fixed(RelocFormat::Rela64) => ELF64.rela,
        };
        table(layout.payload.relocations[section], relocations.len(), relocation)?;
    }
    for (section, &offset) in bin.outsecs.secs.iter().zip(&layout.payload.sections) {
        if section.sh_type == SHT_LLVM_CALL_GRAPH_PROFILE {
            table(offset, (section.size / 8) as usize, &[8])?;
        }
    }
    for (group, &offset) in plan.groups.iter().zip(&layout.payload.group_offsets) {
        table(offset, 1 + group.members.len(), &[4])?;
    }
    if let Some(indices) = &plan.sym_xindex {
        table(layout.tables.extended_indices, indices.len(), &[4])?;
    }
    // The property-note writer already uses the target byte order.
    out[bald_elf_types::EI_DATA] = bald_elf_types::ELFDATA2MSB;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn large_partial_reuse_counts_stored_bytes() {
        let large = 128 << 20;
        let blocks = large / 512;
        assert!(substantial_reuse(large, large, blocks));
        assert!(substantial_reuse(2 * large, large, blocks));
        assert!(!substantial_reuse(2 * large + 1, large, blocks));
        assert!(!substantial_reuse(large - 1, large, blocks));
        assert!(!substantial_reuse(large, large - 1, blocks));
        assert!(!substantial_reuse(large, 2 * large, blocks - 1));
        assert!(!substantial_reuse(large, 2 * large, 0));
    }

    #[test]
    fn fixed_relocations_fill_exactly_the_planned_records() {
        let record = Rela { r_offset: 0x1234, r_info: (3 << 32) | 7, r_addend: -2 };
        for (arch, section, words) in [
            (Arch::Arm, SHT_PROGBITS, &[0x1234u32, 0x307][..]),
            (Arch::Riscv32, SHT_PROGBITS, &[0x1234, 0x307, 0xffff_fffe]),
            (Arch::X86_64, SHT_LLVM_CALL_GRAPH_PROFILE, &[0x1234, 0, 7, 3]),
            (Arch::X86_64, SHT_PROGBITS, &[0x1234, 0, 7, 3, 0xffff_fffe, 0xffff_ffff]),
        ] {
            let Encoding::Fixed(format) = Encoding::for_section(&[], 0, arch, section) else { panic!() };
            let expected: Vec<u8> = words.iter().copied().flat_map(u32::to_le_bytes).collect();
            assert_eq!(format as usize, expected.len());
            // The chunk boundary need not fall between records. Include
            // an unaligned file offset and a short last chunk.
            for (count, sparse) in [(2, false), ((4 << 20) / expected.len() + 3, false), (17, true)] {
                let records = vec![record; count];
                let mut image = Image::new(memmap2::MmapMut::map_anon(count * expected.len() + 2).unwrap(), sparse);
                image.fill(0xaa);
                bald_test_support_par::par(|par| {
                    bald_output_rel_tables::write_relocations(par, &mut image, 1, &records, format)
                })
                .unwrap();
                assert_eq!(image[0], 0xaa);
                assert!(image[1..image.len() - 1].chunks_exact(expected.len()).all(|bytes| bytes == expected));
                assert_eq!(image[image.len() - 1], 0xaa);
            }
        }
    }

    #[test]
    fn alignment_rejects_invalid_and_overflowing_layouts() {
        for alignment in [3, 24] {
            let align = bald_output_rel_compress::file_alignment(alignment, 8, false);
            let invalid = align_up(4, align, "test").unwrap_err();
            assert!(invalid.to_string().contains("power of two"), "{invalid}");
        }

        let overflow = align_up(u64::MAX, 8, "test").unwrap_err();
        assert!(overflow.to_string().contains("overflows u64"), "{overflow}");
    }
}
