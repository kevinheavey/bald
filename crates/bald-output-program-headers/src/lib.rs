//! The ELF header and program headers of a fresh image, as records and then as
//! bytes. The table is built one row at a time, so that `verification/aeneas`
//! can prove what it says.
#![forbid(unsafe_code)]
use anyhow::{Context, Result};
use bald_error::implementation::{integer_context as int_context, missing};

use bald_elf_abi::{Ehdr, Ehdr32, Phdr, Phdr32};
use bald_elf_types::{
    Arch, EI_OSABI, ELF_MAGIC, ELFCLASS64, ELFDATA2LSB, ET_EXEC, EV_CURRENT, PF_R, PF_W, PF_X, PT_DYNAMIC,
    PT_GNU_EH_FRAME, PT_GNU_PROPERTY, PT_GNU_RELRO, PT_GNU_SFRAME, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_NOTE, PT_NULL,
    PT_OPENBSD_NOBTCFI, PT_OPENBSD_WXNEEDED, PT_PHDR, PT_TLS, SHN_LORESERVE, SHN_XINDEX,
};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Segment, ehdr_size, phdr_size, shdr_size};
use bald_layout_records::NoteSegment;
use bald_layout_types::TlsInfo;

const PT_RISCV_ATTRIBUTES: u32 = 0x7000_0003;
const PT_S390_PGSTE: u32 = 0x7000_0000;

#[derive(Clone, Copy)]
pub struct DynamicHeaderSections {
    pub interp: Option<OutputSectionId>,
    pub dynamic: Option<OutputSectionId>,
}

#[derive(Clone, Copy)]
pub struct RelroSegment {
    pub offset: u64,
    pub addr: u64,
    pub size: u64,
}

#[derive(Clone, Copy)]
pub struct ElfHeaderLayout<'a> {
    pub paged: bool,
    pub arch: Arch,
    pub output_machine: u16,
    pub osabi: u8,
    pub abi_version: u8,
    pub lld: bool,
    pub pie: bool,
    /// A GNU-mode PIE executable: ld writes ET_EXEC for one whose lowest
    /// PT_LOAD is not at 0 (`-pie -Ttext-segment=0x400000`).
    pub gnu_pie_executable: bool,
    pub entry_addr: u64,
    pub e_flags: u32,
    pub phnum: u64,
    pub spare_program_headers: u64,
    pub script_phdrs: Option<&'a [Phdr]>,
    pub dynamic: Option<DynamicHeaderSections>,
    pub base: u64,
    pub outsecs: &'a [OutputSection],
    pub segments: &'a [Segment],
    pub load_align: u64,
    /// A PT_PHDR when a LOAD maps the headers.
    pub phdr: bool,
    pub relro: Option<RelroSegment>,
    pub gnu_property_sec: Option<OutputSectionId>,
    pub note_segments: &'a [NoteSegment],
    pub eh_hdr_sec: Option<OutputSectionId>,
    pub sframe_sec: Option<OutputSectionId>,
    pub tls: Option<TlsInfo>,
    pub stack_exec: bool,
    pub gnu_stack: Option<u64>,
    /// lld's `-z nobtcfi` and `-z wxneeded`: PT_OPENBSD_NOBTCFI and PT_OPENBSD_WXNEEDED.
    pub openbsd_nobtcfi: bool,
    pub openbsd_wxneeded: bool,
    pub s390_pgste: bool,
}

/// A LOAD with nothing in the file (NOBITS alone) still names a place in it. The loader maps the file page at that
/// offset over the LOAD's first page, so where another LOAD's file bytes share that page it must be theirs: the same
/// file page those bytes come from. Otherwise the lowest offset congruent to its address, as GNU ld gives: past the
/// end, llvm-objcopy refuses the image. A section can raise `p_align` beyond the page that the loader maps.
fn empty_load_offset(segments: &[Segment], seg: &Segment, page: u64, p_align: u64) -> u64 {
    let page = seg.vaddr & !(page.max(1) - 1);
    let mut at = seg.vaddr % p_align.max(1);
    let mut nearest = 0;
    for other in segments {
        if other.filesz != 0
            && other.vaddr < seg.vaddr
            && other.vaddr >= nearest
            && other.vaddr.saturating_add(other.filesz) > page
        {
            nearest = other.vaddr;
            at = other.offset + (seg.vaddr - other.vaddr);
        }
    }
    at
}

/// Whether writable or executable bytes lie between `below` and the RELRO region at `start`.
fn shares_relro_page(outsecs: &[OutputSection], below: u64, start: u64) -> bool {
    use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE};
    for o in outsecs {
        if o.flags & SHF_ALLOC != 0
            && o.flags & (SHF_WRITE | SHF_EXECINSTR) != 0
            && !(o.flags & SHF_TLS != 0 && o.is_nobits())
            && o.size != 0
            && o.addr < start
            && o.addr.saturating_add(o.size) > below
        {
            return true;
        }
    }
    false
}

/// The loader protects PT_GNU_RELRO from its start rounded down to a page. When that page also holds writable or
/// executable bytes below the region (a script put `.data` just before the RELRO sections), protecting it would fault
/// their first write or fetch: start at the next page instead, which protects less but never what must stay writable.
fn relro_off_shared_page(outsecs: &[OutputSection], relro: RelroSegment, page: u64) -> RelroSegment {
    let below = relro.addr & !(page.max(1) - 1);
    if page <= 1 || below == relro.addr || !shares_relro_page(outsecs, below, relro.addr) {
        return relro;
    }
    let end = relro.addr.saturating_add(relro.size);
    let start = (below.saturating_add(page)).min(end);
    RelroSegment { offset: relro.offset + (start - relro.addr), addr: start, size: end - start }
}

pub fn write_elf_headers(
    par: &bald_par::Par,
    out: &mut [u8],
    layout: ElfHeaderLayout<'_>,
    shoff: u64,
    shnum: u64,
) -> Result<()> {
    let ehdr = elf_header(&layout, shoff, shnum)?;
    let shape = (layout.arch, layout.gnu_pie_executable);
    // A script's PHDRS command replaces the whole table: it named the
    // segments, their types, their order and what goes in them.
    if let Some(script) = layout.script_phdrs {
        return write_headers(par, out, shape, &ehdr, layout.phnum, script);
    }
    write_headers(par, out, shape, &ehdr, layout.phnum, &program_headers(&layout)?)
}

/// The ELF header of a file with `shnum` section headers at `shoff`. The
/// headers are built once as ELF64 and narrowed when writing ELF32.
fn elf_header(layout: &ElfHeaderLayout<'_>, shoff: u64, shnum: u64) -> Result<Ehdr> {
    let arch = layout.arch;
    let (ehdr_len, phdr_len) = (ehdr_size(arch), phdr_size(arch));
    let phnum = u16::try_from(layout.phnum).map_err(|e| int_context(e, "too many ELF program headers"))?;
    let (header_shnum, header_shstrndx) = encoded_section_counts(shnum)?;
    if (shnum == 0) != (shoff == 0) {
        return Err(bald_error::internal("internal error: section-header offset and count disagree"));
    }
    let mut ident = [0u8; 16];
    ident[..4].copy_from_slice(&ELF_MAGIC);
    ident[4] = ELFCLASS64;
    ident[5] = ELFDATA2LSB;
    ident[6] = EV_CURRENT;
    ident[EI_OSABI] = layout.osabi;
    ident[bald_elf_types::EI_ABIVERSION] = layout.abi_version;
    Ok(Ehdr {
        e_ident: ident,
        // PIE executables are ET_DYN so the loader relocates them (and ASLR
        // applies); non-PIE stays ET_EXEC.
        e_type: if layout.pie { 3 } else { ET_EXEC },
        e_machine: layout.output_machine,
        e_version: 1,
        e_entry: layout.entry_addr,
        e_phoff: if phnum == 0 { 0 } else { ehdr_len },
        e_shoff: shoff,
        e_flags: layout.e_flags,
        e_ehsize: u16::try_from(ehdr_len).map_err(|e| int_context(e, "ELF header size exceeds u16"))?,
        e_phentsize: if phnum == 0 {
            0
        } else {
            u16::try_from(phdr_len).map_err(|e| int_context(e, "program-header size exceeds u16"))?
        },
        e_phnum: phnum,
        // With no section header table there is nothing to describe: the
        // entry size and the name-table index are zero too, as ld leaves
        // them under -z nosectionheader.
        e_shentsize: if shnum == 0 {
            0
        } else {
            u16::try_from(shdr_size(arch)).map_err(|e| int_context(e, "section-header size exceeds u16"))?
        },
        e_shnum: header_shnum,
        e_shstrndx: header_shstrndx,
    })
}

/// The program header table: a row for each segment that layout planned, and then the spare ones.
fn program_headers(layout: &ElfHeaderLayout<'_>) -> Result<Vec<Phdr>> {
    let mut rows = segment_rows(layout)?;
    let real_phnum = layout
        .phnum
        .checked_sub(layout.spare_program_headers)
        .context("spare program-header count exceeds total count")?;
    if rows.len() as u64 != real_phnum {
        return Err(bald_error::internal("internal error: planned and emitted real program-header counts differ"));
    }
    for _ in 0..layout.spare_program_headers {
        rows.push(blank(PT_NULL));
    }
    Ok(rows)
}

fn segment_rows(layout: &ElfHeaderLayout<'_>) -> Result<Vec<Phdr>> {
    let mut rows = Vec::with_capacity(
        usize::try_from(layout.phnum).map_err(|e| int_context(e, "program-header count exceeds address space"))?,
    );
    let out = &mut rows;
    // PT_PHDR and PT_INTERP must precede the LOADs.
    push(out, layout, table_row(layout)?);
    push(out, layout, interp_row(layout)?);
    if !layout.lld {
        push_riscv(out, layout);
    }
    push_loads(out, layout);
    let dynamic = dynamic_row(layout)?;
    let property = property_row(layout)?;
    let eh_frame = eh_frame_row(layout)?;
    let sframe = sframe_row(layout)?;
    // uClibc-ng's loader reads PT_TLS with the load bias that it learns from
    // PT_DYNAMIC, so DYNAMIC goes first in both modes.
    // The rest in the reference linker's order. lld's createPhdrs: TLS, DYNAMIC, GNU_RELRO,
    // GNU_EH_FRAME, GNU_STACK, OPENBSD_NOBTCFI, OPENBSD_WXNEEDED, GNU_PROPERTY, the NOTEs,
    // then the machine's own (ARM_EXIDX, RISCV_ATTRIBUTES). BFD's
    // _bfd_elf_map_sections_to_segments: DYNAMIC, the NOTEs, TLS,
    // GNU_PROPERTY, GNU_EH_FRAME, GNU_SFRAME, GNU_STACK, GNU_RELRO, with
    // RISC-V's modify_segment_map putting RISCV_ATTRIBUTES right after
    // PHDR and INTERP.
    if layout.lld {
        push(out, layout, dynamic);
        push(out, layout, tls_row(layout));
        push(out, layout, relro_row(layout));
        push(out, layout, eh_frame);
        push(out, layout, sframe);
        push_stack(out, layout);
        push_openbsd(out, layout);
        push(out, layout, property);
        push_notes(out, layout);
        push(out, layout, exidx_row(layout));
        push_riscv(out, layout);
    } else {
        push(out, layout, dynamic);
        push_notes(out, layout);
        push(out, layout, tls_row(layout));
        push(out, layout, property);
        push(out, layout, eh_frame);
        push(out, layout, sframe);
        push(out, layout, exidx_row(layout));
        push_stack(out, layout);
        push_openbsd(out, layout);
        push_mbind(out, layout);
        push(out, layout, relro_row(layout));
    }
    if layout.s390_pgste {
        rows.push(Phdr { p_align: 8, ..blank(PT_S390_PGSTE) });
    }
    Ok(rows)
}

/// Add a row. A segment inside a LOAD is loaded where that is: its p_paddr
/// follows the LOAD's, which a script's AT can move.
fn push(rows: &mut Vec<Phdr>, layout: &ElfHeaderLayout<'_>, row: Option<Phdr>) {
    if let Some(mut row) = row {
        if let Some(paddr) = load_address(layout.segments, row.p_vaddr) {
            row.p_paddr = paddr;
        }
        rows.push(row);
    }
}

/// A row of zeros.
fn blank(p_type: u32) -> Phdr {
    Phdr { p_type, p_flags: 0, p_offset: 0, p_vaddr: 0, p_paddr: 0, p_filesz: 0, p_memsz: 0, p_align: 0 }
}

/// PT_PHDR. The table is wherever the LOAD that maps it puts it. A script
/// may leave the headers out of every LOAD, and then there is no
/// address to give: an image with an interpreter needs one, which ld
/// reports as this error; anything else goes without PT_PHDR, as
/// GNU ld and lld leave it out (layout counted no slot for it). Which
/// images have one at all is `has_phdr_header`'s rule.
fn table_row(layout: &ElfHeaderLayout<'_>) -> Result<Option<Phdr>> {
    if !layout.phdr {
        return Ok(None);
    }
    let ehdr_len = ehdr_size(layout.arch);
    let table_size = layout.phnum.checked_mul(phdr_size(layout.arch)).context("program-header table size overflows")?;
    let table_end = ehdr_len.checked_add(table_size).context("program-header table size overflows")?;
    let Some(seg) = bald_layout_placement::header_segment(layout.segments, ehdr_len, table_end) else {
        if !layout.lld && interp(layout).is_some() {
            return Err(bald_error::invalid_invocation(
                "PHDR segment not covered by LOAD segment: the script leaves no room \
                 for the program headers below its first section",
            ));
        }
        return Ok(None);
    };
    let vaddr = seg.vaddr + (ehdr_len - seg.offset);
    Ok(Some(readonly_phdr(PT_PHDR, ehdr_len, vaddr, table_size, layout.arch.word_size())))
}

fn interp(layout: &ElfHeaderLayout<'_>) -> Option<OutputSectionId> {
    layout.dynamic?.interp
}

fn interp_row(layout: &ElfHeaderLayout<'_>) -> Result<Option<Phdr>> {
    let Some(id) = interp(layout) else {
        return Ok(None);
    };
    let sec = section(layout, id, "internal error: missing interpreter output section")?;
    Ok(Some(section_phdr(PT_INTERP, sec, 1)))
}

fn push_loads(rows: &mut Vec<Phdr>, layout: &ElfHeaderLayout<'_>) {
    for seg in layout.segments {
        rows.push(load_row(layout, seg));
    }
}

/// Under -N/-n nothing in the image is page-separated, and saying otherwise would claim an alignment the file does not
/// have: 1, or a script's widest section alignment, as GNU ld and lld give. A section aligned beyond the page raises it,
/// as in lld. The loader ignores that for a LOAD at a fixed address. One without file bytes that starts elsewhere would
/// then need an offset that can lie past the end of the file, so it states the page. lld's files reach that offset.
fn load_alignment(layout: &ElfHeaderLayout<'_>, seg: &Segment) -> u64 {
    if layout.load_align == 1 {
        return seg.align.max(1);
    }
    let widest = layout.load_align.max(seg.align);
    let fixed = !layout.lld && !layout.pie && seg.filesz == 0;
    if fixed && !seg.vaddr.is_multiple_of(widest) { layout.load_align } else { widest }
}

fn load_row(layout: &ElfHeaderLayout<'_>, seg: &Segment) -> Phdr {
    let p_align = load_alignment(layout, seg);
    Phdr {
        p_type: PT_LOAD,
        p_flags: seg.flags,
        p_offset: if seg.filesz == 0 {
            empty_load_offset(layout.segments, seg, layout.load_align, p_align)
        } else {
            seg.offset
        },
        p_vaddr: seg.vaddr,
        // Only a script's AT separates the two: firmware runs .data from
        // RAM and is flashed with it sitting in ROM.
        p_paddr: seg.paddr,
        p_filesz: seg.filesz,
        p_memsz: seg.memsz,
        p_align,
    }
}

fn relro_row(layout: &ElfHeaderLayout<'_>) -> Option<Phdr> {
    let relro = relro_off_shared_page(layout.outsecs, layout.relro?, layout.load_align);
    let mut row = readonly_phdr(PT_GNU_RELRO, relro.offset, relro.addr, relro.size, 1);
    // The region is rounded out to a page its LOAD may only reserve in
    // memory (nothing written follows `.got`): the file holds no more of
    // it than of that LOAD, as in lld. Past the end of the file,
    // llvm-objcopy refuses the image.
    for seg in layout.segments {
        if seg.vaddr <= relro.addr && relro.addr < seg.vaddr + seg.memsz {
            row.p_filesz = relro.size.min((seg.vaddr + seg.filesz).saturating_sub(relro.addr));
            break;
        }
    }
    // Zero-filled sections can lie past the end of the file.
    if row.p_filesz == 0 {
        row.p_offset = 0;
    }
    Some(row)
}

fn dynamic_row(layout: &ElfHeaderLayout<'_>) -> Result<Option<Phdr>> {
    let Some(DynamicHeaderSections { dynamic: Some(id), .. }) = layout.dynamic else {
        return Ok(None);
    };
    let sec = section(layout, id, "internal error: missing dynamic output section")?;
    Ok(Some(Phdr { p_flags: dynamic_access(sec.flags), ..section_phdr(PT_DYNAMIC, sec, sec.align) }))
}

/// glibc relocates the table in place unless PT_DYNAMIC says
/// it is read-only, which `-z rodynamic` needs it to say.
fn dynamic_access(flags: u64) -> u32 {
    if flags & bald_elf_types::SHF_WRITE != 0 { PF_R | PF_W } else { PF_R }
}

fn property_row(layout: &ElfHeaderLayout<'_>) -> Result<Option<Phdr>> {
    let Some(id) = layout.gnu_property_sec else {
        return Ok(None);
    };
    let align = if layout.arch.is_32bit() { 4 } else { 8 };
    let sec = section(layout, id, "internal error: missing GNU property output section")?;
    Ok(Some(section_phdr(PT_GNU_PROPERTY, sec, align)))
}

fn eh_frame_row(layout: &ElfHeaderLayout<'_>) -> Result<Option<Phdr>> {
    let Some(id) = layout.eh_hdr_sec else {
        return Ok(None);
    };
    let sec = section(layout, id, "internal error: missing EH-frame header output section")?;
    // A script can raise the alignment of the generated search table.
    Ok(Some(section_phdr(PT_GNU_EH_FRAME, sec, sec.align.max(4))))
}

fn sframe_row(layout: &ElfHeaderLayout<'_>) -> Result<Option<Phdr>> {
    let Some(id) = layout.sframe_sec else {
        return Ok(None);
    };
    Ok(Some(section_phdr(PT_GNU_SFRAME, section(layout, id, "internal error: missing SFrame output section")?, 8)))
}

fn tls_row(layout: &ElfHeaderLayout<'_>) -> Option<Phdr> {
    let tls = layout.tls?;
    Some(Phdr {
        p_type: PT_TLS,
        p_flags: PF_R,
        p_offset: tls.offset,
        p_vaddr: tls.vaddr,
        p_paddr: tls.paddr,
        p_filesz: tls.filesz,
        p_memsz: tls.memsz,
        p_align: tls.align,
    })
}

/// The unwind index table, which the EHABI unwinder finds through this.
fn exidx_row(layout: &ElfHeaderLayout<'_>) -> Option<Phdr> {
    if !layout.arch.is_arm() {
        return None;
    }
    let exidx = bald_arm_exidx::segment(layout.outsecs)?;
    Some(section_phdr(bald_elf_arm::PT_ARM_EXIDX, exidx, 4))
}

/// `-z stack-size=N` asks the loader for a stack of N bytes, and the
/// header's p_memsz is the whole of how that is said.
fn push_stack(rows: &mut Vec<Phdr>, layout: &ElfHeaderLayout<'_>) {
    if let Some(p_memsz) = layout.gnu_stack {
        let p_flags = if layout.stack_exec { PF_R | PF_W | PF_X } else { PF_R | PF_W };
        let p_align = gnu_stack_align(layout.arch, layout.lld);
        rows.push(Phdr { p_flags, p_memsz, p_align, ..blank(PT_GNU_STACK) });
    }
}

fn push_notes(rows: &mut Vec<Phdr>, layout: &ElfHeaderLayout<'_>) {
    for note in layout.note_segments {
        push(rows, layout, Some(readonly_phdr(PT_NOTE, note.offset.get(), note.address, note.size, note.align)));
    }
}

/// Binutils reconstructs this segment when stripping RISC-V images. It
/// must have a program-header slot even though the attributes are not loaded.
fn push_riscv(rows: &mut Vec<Phdr>, layout: &ElfHeaderLayout<'_>) {
    if layout.arch.is_riscv() {
        for sec in layout.outsecs {
            if sec.sh_type == bald_elf_types::SHT_RISCV_ATTRIBUTES {
                push(rows, layout, Some(section_phdr(PT_RISCV_ATTRIBUTES, sec, sec.align)));
            }
        }
    }
}

fn push_mbind(rows: &mut Vec<Phdr>, layout: &ElfHeaderLayout<'_>) {
    for sec in layout.outsecs {
        push(rows, layout, bald_layout_mbind::segment(sec, layout.paged));
    }
}

/// lld's OpenBSD markers name no section: PF_X, all else 0. GNU ld ignores the keywords.
fn push_openbsd(rows: &mut Vec<Phdr>, layout: &ElfHeaderLayout<'_>) {
    if layout.openbsd_nobtcfi {
        rows.push(Phdr { p_flags: PF_X, ..blank(PT_OPENBSD_NOBTCFI) });
    }
    if layout.openbsd_wxneeded {
        rows.push(Phdr { p_flags: PF_X, ..blank(PT_OPENBSD_WXNEEDED) });
    }
}

/// The load address of a byte inside a LOAD.
fn load_address(segments: &[Segment], vaddr: u64) -> Option<u64> {
    for seg in segments {
        if seg.vaddr <= vaddr && vaddr < seg.vaddr + seg.memsz.max(1) {
            return Some(seg.paddr + (vaddr - seg.vaddr));
        }
    }
    None
}

/// PT_GNU_STACK's p_align: BFD's `elf_backend_stack_align`, 16 unless a
/// backend says otherwise (SH: 8); lld writes 0.
pub fn gnu_stack_align(arch: Arch, lld: bool) -> u64 {
    if lld {
        0
    } else if arch.is_sh4() {
        8
    } else {
        16
    }
}

/// A read-only segment whose file and memory images are the same size.
fn readonly_phdr(p_type: u32, offset: u64, addr: u64, size: u64, align: u64) -> Phdr {
    Phdr {
        p_type,
        p_flags: PF_R,
        p_offset: offset,
        p_vaddr: addr,
        p_paddr: addr,
        p_filesz: size,
        p_memsz: size,
        p_align: align,
    }
}

/// A read-only segment covering exactly the output section `sec`.
fn section_phdr(p_type: u32, sec: &OutputSection, align: u64) -> Phdr {
    readonly_phdr(p_type, sec.offset.get(), sec.addr, sec.size, align)
}

/// The output section `id`, which layout promised.
fn section<'a>(layout: &ElfHeaderLayout<'a>, id: OutputSectionId, absent: &'static str) -> Result<&'a OutputSection> {
    match layout.outsecs.get(id.index()) {
        Some(sec) => Ok(sec),
        None => Err(bald_error::internal(absent)),
    }
}

fn encoded_section_counts(shnum: u64) -> Result<(u16, u16)> {
    if shnum == 0 {
        return Ok((0, 0));
    }
    let shstrndx = shnum - 1;
    u32::try_from(shnum).map_err(|e| int_context(e, "too many ELF section headers"))?;
    let header_shnum = if shnum >= u64::from(SHN_LORESERVE) {
        0
    } else {
        u16::try_from(shnum).map_err(|e| int_context(e, "ELF section count exceeds u16"))?
    };
    let header_shstrndx = if shstrndx >= u64::from(SHN_LORESERVE) {
        SHN_XINDEX
    } else {
        u16::try_from(shstrndx).map_err(|e| int_context(e, "section-name table index exceeds u16"))?
    };
    Ok((header_shnum, header_shstrndx))
}

/// The lowest address of a LOAD.
fn lowest_load(phdrs: &[Phdr]) -> Option<u64> {
    let mut lowest = None;
    for row in phdrs {
        if row.p_type == PT_LOAD && lowest.is_none_or(|vaddr| row.p_vaddr < vaddr) {
            lowest = Some(row.p_vaddr);
        }
    }
    lowest
}

/// Narrow both header tables and validate their one contiguous output range
/// before mutating the output image.
fn write_headers(
    par: &bald_par::Par,
    out: &mut [u8],
    (arch, gnu_pie_executable): (Arch, bool),
    ehdr: &Ehdr,
    expected_phnum: u64,
    phdrs: &[Phdr],
) -> Result<()> {
    if phdrs.len() as u64 != expected_phnum {
        return Err(bald_error::internal("internal error: planned and emitted program-header counts differ"));
    }
    // BFD's assign_file_positions_except_relocs: a PIE whose lowest PT_LOAD
    // p_vaddr is non-zero cannot be relocated as a whole, so it is ET_EXEC.
    let mut ehdr = *ehdr;
    if gnu_pie_executable && lowest_load(phdrs).is_some_and(|vaddr| vaddr != 0) {
        ehdr.e_type = ET_EXEC;
    }
    if arch.is_32bit() {
        put_narrow(out, &ehdr, phdrs)?;
    } else {
        put(out, ehdr_bytes(&ehdr), phdr_bytes(phdrs))?;
    }
    if arch.big_endian() {
        swap_headers(par, out, arch, phdrs.len());
    }
    Ok(())
}

// The native records are the bytes of a little-endian ELF64 file.
fn ehdr_bytes(ehdr: &Ehdr) -> &[u8] {
    bytemuck::bytes_of(ehdr)
}

fn phdr_bytes(phdrs: &[Phdr]) -> &[u8] {
    bytemuck::cast_slice(phdrs)
}

/// Write one table behind the other at the start of the image.
fn put(out: &mut [u8], ehdr: &[u8], phdrs: &[u8]) -> Result<()> {
    let end = ehdr.len().checked_add(phdrs.len()).context("ELF header-table range overflows")?;
    let Some(destination) = out.get_mut(..end) else {
        return Err(missing("ELF header tables exceed the output image"));
    };
    let (ehdr_out, phdr_out) = destination.split_at_mut(ehdr.len());
    ehdr_out.copy_from_slice(ehdr);
    phdr_out.copy_from_slice(phdrs);
    Ok(())
}

fn put_narrow(out: &mut [u8], ehdr: &Ehdr, phdrs: &[Phdr]) -> Result<()> {
    let phdrs = phdrs.iter().map(Phdr32::try_from).collect::<std::result::Result<Vec<_>, _>>()?;
    put(out, bytemuck::bytes_of(&Ehdr32::try_from(ehdr)?), bytemuck::cast_slice(&phdrs))
}

/// Turn the headers of an image around for a big-endian target.
fn swap_headers(par: &bald_par::Par, out: &mut [u8], arch: Arch, phnum: usize) {
    let class = bald_elf_byteorder::Class::of(arch.is_32bit());
    let (ehdr_out, rest) = out.split_at_mut(ehdr_size(arch) as usize);
    ehdr_out[bald_elf_types::EI_DATA] = bald_elf_types::ELFDATA2MSB;
    bald_elf_byteorder::swap_records(par, ehdr_out, class.ehdr);
    bald_elf_byteorder::swap_records(par, &mut rest[..phnum * phdr_size(arch) as usize], class.phdr);
}

#[cfg(test)]
mod tests {
    use super::{Arch, Ehdr, Phdr, ehdr_bytes, ehdr_size, phdr_bytes};

    /// `scripts/crates-aeneas-elf.toml` states these layouts for the proofs.
    #[test]
    fn native_records_are_their_little_endian_fields() {
        let ehdr = Ehdr {
            e_ident: *b"0123456789abcdef",
            e_type: 0x0102,
            e_machine: 0x0304,
            e_version: 0x0506_0708,
            e_entry: 0x1112_1314_1516_1718,
            e_phoff: 0x2122_2324_2526_2728,
            e_shoff: 0x3132_3334_3536_3738,
            e_flags: 0x4142_4344,
            e_ehsize: 0x4546,
            e_phentsize: 0x4748,
            e_phnum: 0x494a,
            e_shentsize: 0x4b4c,
            e_shnum: 0x4d4e,
            e_shstrndx: 0x4f50,
        };
        let mut bytes = b"0123456789abcdef".to_vec();
        bytes.extend([2, 1, 4, 3, 8, 7, 6, 5]);
        for start in [0x11, 0x21, 0x31] {
            bytes.extend((start..start + 8).rev());
        }
        bytes.extend([0x44, 0x43, 0x42, 0x41]);
        for low in [0x46, 0x48, 0x4a, 0x4c, 0x4e, 0x50] {
            bytes.extend([low, low - 1]);
        }
        assert_eq!(ehdr_bytes(&ehdr), bytes);

        let phdr = Phdr {
            p_type: 0x0102_0304,
            p_flags: 0x0506_0708,
            p_offset: 0x1112_1314_1516_1718,
            p_vaddr: 0x2122_2324_2526_2728,
            p_paddr: 0x3132_3334_3536_3738,
            p_filesz: 0x4142_4344_4546_4748,
            p_memsz: 0x5152_5354_5556_5758,
            p_align: 0x6162_6364_6566_6768,
        };
        let mut bytes = vec![4, 3, 2, 1, 8, 7, 6, 5];
        for start in [0x11, 0x21, 0x31, 0x41, 0x51, 0x61] {
            bytes.extend((start..start + 8).rev());
        }
        assert_eq!(phdr_bytes(&[phdr, phdr]), [bytes.clone(), bytes].concat());
        assert_eq!(ehdr_size(Arch::X86_64), 64);
        assert_eq!(ehdr_size(Arch::X86), 52);
    }
}
