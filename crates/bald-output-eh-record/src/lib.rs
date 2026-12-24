//! Writes the records of `.eh_frame`: their input bytes with relocated fields.

use anyhow::Result;
use bald_binary_write::signed32;
use bald_eh_frame_policy::errors::{absolute_in_pic, range_error};
use bald_eh_frame_runs::relocs::Cursor;
use bald_eh_frame_runs::stores::{self, Relocate, Store};
use bald_eh_frame_runs::{Fault, Records, Render};
use bald_elf_abi::Rela;
use bald_elf_types::Arch;
use bald_error::implementation::anyhow_context_message as context_error;
use bald_error::implementation::{literal, missing};
use bald_input_cache_types::FdeOutputSlot;
use bald_input_types::{FileRef, InputSectionId, InputSymbolId, ObjectFile, SymbolId, SymbolValue};
use bald_layout_merge_types::{FragMap, OutputSection, OutputSectionId};
use bald_layout_placement::{MERGE_SEC, Placement};
use bald_layout_script_types::{EhFrames, Frag, FragKind};
use bald_layout_types::Layout;
use bald_output_compare::scratch::clear_gap;
use bald_output_eh_reloc::{EhReloc, Field, RvKind, kind as eh_reloc_kind};
use bald_reloc_records::Relocations;
use bald_reloc_scan::GF_DYNAMIC;
use bald_resolve_types::Resolution;

pub mod runs;

#[derive(Clone, Copy)]
pub struct FrameSections {
    pub frame: OutputSectionId,
    pub header: Option<OutputSectionId>,
}

#[derive(Clone, Copy)]
pub struct EhLayout<'a, 'link> {
    pub arch: Arch,
    pub lld: bool,
    pub outsecs: &'a [OutputSection],
    pub sections: Option<FrameSections>,
    pub eh: &'a EhFrames,
    deletions: &'a bald_layout_placement::Deletions,
    values: &'a [&'link [SymbolValue]],
    symbol_flags: &'a [&'link [u8]],
    placements: &'a [&'link mut [Placement]],
    merge: &'a [FragMap<'link>],
    /// Which globals a shared library defines (`GF_DYNAMIC`), to tell an
    /// import the link gave no address from a symbol that is zero.
    global_flags: &'a [u8],
    resolution: &'a Resolution<'link>,
    got: &'a bald_got_types::GotTable,
    got_addr: u64,
    /// A PIE or a shared library.
    pic: bool,
}
impl<'a, 'link> EhLayout<'a, 'link> {
    pub fn new(layout: &'a Layout<'link>, resolution: &'a Resolution<'link>) -> Self {
        Self {
            deletions: &layout.relocations.deletions,
            arch: layout.target.arch,
            lld: layout.target.lld,
            outsecs: &layout.sections.outsecs,
            sections: layout.synthetic.eh_sec.map(|frame| FrameSections { frame, header: layout.synthetic.eh_hdr_sec }),
            eh: &layout.synthetic.eh,
            values: &layout.symbols.values,
            symbol_flags: &layout.symbols.symbol_flags,
            placements: &layout.sections.placements,
            merge: &layout.sections.merge,
            global_flags: &layout.relocations.global_flags,
            resolution,
            got: &layout.synthetic.got,
            got_addr: layout.synthetic.got_addr,
            pic: layout.image.pie || layout.dynamic.shared,
        }
    }

    /// Whether symbol `id` of `obj` is an import: its value is the
    /// canonical PLT entry or copy the relocation scan asked for, or
    /// nothing.
    #[cold]
    fn imported(&self, obj: &ObjectFile<'_>, id: InputSymbolId) -> bool {
        let Some(index) = id.sym.index().checked_sub(obj.first_global) else {
            return false;
        };
        match self.resolution.file_globals[id.file.index()].get(index) {
            Some(global) => self.global_flags[global.index()] & GF_DYNAMIC != 0,
            None => false,
        }
    }

    /// A section symbol's addend is an input offset. Resolve that coordinate
    /// before applying the relocation, just as the ordinary section writer
    /// does: neither fragment merging nor instruction deletion is linear.
    #[inline]
    fn section_target(&self, obj: &ObjectFile<'_>, id: InputSymbolId, value: u64, addend: i64) -> Result<(u64, i64)> {
        // Assigned values answer S+0 and every linear S+A without further input loads.
        if addend == 0 || (self.deletions.is_empty() && self.merge.is_empty()) {
            return Ok((value, addend));
        }
        let symbol = &obj.symbols[id.sym.index()];
        if symbol.sym_type() != bald_elf_types::STT_SECTION {
            return Ok((value, addend));
        }
        let Some(section) = obj.sym_real_section(id.sym.index()) else {
            return Ok((value, addend));
        };
        let placement = self.placements[id.file.index()][section.index()];
        if placement.out_sec == MERGE_SEC {
            let map = &self.merge[placement.merge_map().index()];
            let offset = symbol.st_value.wrapping_add_signed(addend);
            let address = map.map_addr(self.outsecs, offset).map_err(|_| {
                let name = String::from_utf8_lossy(obj.section_name(&obj.sections[section.index()]));
                let text = format!("{}:({name}): offset {offset:#x} is outside the section", obj.name);
                bald_error::message(bald_error_core::ErrorKind::InvalidInput, text).into_anyhow()
            })?;
            return Ok((address, 0));
        }
        Ok((value, self.deletions.remap_addend(InputSectionId::new(id.file, section), symbol.st_value, addend, 0)))
    }
}
/// The output `.eh_frame` that records go to.
pub struct FragContext<'a, 'b, 'link> {
    pub files: &'a [FileRef<'link>],
    pub layout: &'a EhLayout<'b, 'link>,
    pub osec: &'a OutputSection,
    pub recording: bool,
}
/// What the tables of the link need from the records of a run.
pub struct WrittenRun {
    pub fdes: Vec<(u64, u64)>,
    // Only the cold GNU header-validation replay needs complete ranges.
    pub ranges: Vec<u64>,
    pub slots: Vec<(usize, FdeOutputSlot)>,
}
enum SectionRelocations<'a> {
    Borrowed(&'a Relocations<'a>),
    Sorted(Vec<Rela>),
}
impl SectionRelocations<'_> {
    fn view(&self) -> Relocations<'_> {
        match self {
            Self::Borrowed(rows) => **rows,
            Self::Sorted(rows) => Relocations::Full(rows),
        }
    }
}

/// Why a record is not written.
enum Halt {
    /// It needs the extended relocations.
    Extend(usize),
    Failed(anyhow::Error),
}
impl From<anyhow::Error> for Halt {
    fn from(error: anyhow::Error) -> Self {
        Self::Failed(error)
    }
}

/// What the records of one input section share. They are consecutive: look
/// these up, and sort the relocations (rarely needed), once for all of them.
struct InputFrames<'a, 'link> {
    id: InputSectionId,
    obj: &'a ObjectFile<'link>,
    bytes: &'a [u8],
    relas: SectionRelocations<'a>,
    values: &'a [SymbolValue],
    symbol_flags: &'a [u8],
}

/// Copies and relocates records.
/// `BE`: the target is big-endian, and so is every field written here.
struct Renderer<'c, 'a, 'b, 'link, const BE: bool, const REPLAY: bool, const EXTENDED: bool> {
    context: &'c FragContext<'a, 'b, 'link>,
    frags: &'c [Frag],
    collect_fdes: bool,
    written: WrittenRun,
    section: Option<InputFrames<'a, 'link>>,
    cursor: Cursor,
    last_kind: (u32, Option<Field>),
}
impl<'c, 'a, 'b, 'link, const BE: bool, const REPLAY: bool, const EXTENDED: bool>
    Renderer<'c, 'a, 'b, 'link, BE, REPLAY, EXTENDED>
{
    fn new(context: &'c FragContext<'a, 'b, 'link>, frags: &'c [Frag]) -> Self {
        let FragContext { layout, recording, .. } = *context;
        // LLD's records may have an unknown encoding when no table indexes them.
        let indexed = !layout.lld || !matches!(layout.eh.table, bald_eh_frame_policy::Table::Omit);
        let collect_fdes = indexed && (REPLAY || layout.sections.is_some_and(|sections| sections.header.is_some()));
        let capacity = frags.len().min(layout.eh.fde_count);
        Self {
            context,
            frags,
            collect_fdes,
            written: WrittenRun {
                fdes: Vec::with_capacity(if collect_fdes { capacity } else { 0 }),
                ranges: if REPLAY && !layout.lld { Vec::with_capacity(capacity) } else { Vec::new() },
                slots: if recording { Vec::with_capacity(capacity) } else { Vec::new() },
            },
            section: None,
            cursor: Cursor::default(),
            last_kind: (0, None),
        }
    }

    /// Look up the input section of the next record, unless the last one had the same.
    #[inline(always)]
    fn enter(&mut self, id: InputSectionId) -> Result<()> {
        if self.section.as_ref().is_some_and(|section| section.id == id) {
            return Ok(());
        }
        self.section = Some(self.context.open(id)?);
        self.cursor = Cursor::default();
        Ok(())
    }
}
#[inline(always)]
fn rewritten<'a, const EXTENDED: bool>(eh: &'a EhFrames, frag: &Frag) -> Option<&'a bald_eh_frame_rewrite::Record> {
    if EXTENDED { eh.rewrite_record(frag.out_off) } else { None }
}

/// The bytes of a record before its relocations.
#[inline(always)]
fn contents<'a>(rewrite: Option<&'a bald_eh_frame_rewrite::Record>, original: &'a [u8]) -> &'a [u8] {
    match rewrite {
        Some(record) => record.bytes.as_slice(),
        None => original,
    }
}

/// Make the pointers that the link gave a relative encoding, and that no relocation stored, relative.
#[cold]
fn relative_fields<const BE: bool>(
    converted: &bald_eh_frame_rewrite::Record,
    relas: Relocations<'_>,
    frag: &Frag,
    frag_addr: u64,
    out: &mut [u8],
) -> Result<()> {
    for &input in &converted.fields {
        if relas.iter().any(|r| r.r_offset == u64::from(frag.in_off) + input as u64 && r.rtype() != 0) {
            continue;
        }
        let field = converted.offset(input);
        let value = bald_elf_byteorder::read(out, field, converted.width, BE)
            .ok_or_else(|| missing("converted EH pointer exceeds its record"))?;
        if value != 0 || input == 8 {
            let value = value.wrapping_sub(frag_addr + field as u64);
            bald_elf_byteorder::write(out, field, converted.width, BE, value);
        }
    }
    Ok(())
}

/// Take the deleted jumps of an FDE's function out of its range. Whether nothing is left of it.
// x86 basic-block relaxation removes only a tail jump. Its FDE
// range is a constant (unlike RISC-V label-difference relocations).
#[cold]
fn shorten(
    deletions: &bald_layout_placement::Deletions,
    obj: &ObjectFile<'_>,
    relas: Relocations<'_>,
    frag: &Frag,
    pc_enc: u8,
    out: &mut [u8],
) -> Result<bool> {
    for rela in relas {
        if rela.r_offset != u64::from(frag.in_off) + 8 {
            continue;
        }
        let symbol = &obj.symbols[rela.sym() as usize];
        let Some(section) = obj.sym_real_section(rela.sym() as usize) else {
            continue;
        };
        let id = InputSectionId::new(frag.section.file(), section);
        if deletions.section(id).is_none() {
            continue;
        }
        let width = match pc_enc & 0x0f {
            0 | 4 | 12 => 8,
            3 | 11 => 4,
            2 | 10 => 2,
            _ => return Err(literal("unsupported FDE range encoding for basic-block relaxation")),
        };
        let start = symbol.st_value.wrapping_add_signed(rela.r_addend);
        let range = out.get_mut(8 + width..8 + 2 * width).ok_or_else(|| missing("truncated FDE range"))?;
        let mut raw = [0u8; 8];
        raw[..width].copy_from_slice(range);
        let size = deletions.remap_size(id, start, u64::from_le_bytes(raw));
        range.copy_from_slice(&size.to_le_bytes()[..width]);
        return Ok(size == 0 && u64::from_le_bytes(raw) != 0);
    }
    Ok(false)
}

/// Whether `frag` is an FDE whose CIE the link gave a relative encoding.
#[inline]
fn relative_fde(eh: &EhFrames, frag: &Frag) -> bool {
    match frag.kind {
        FragKind::Fde { cie, .. } => match eh.frags[cie.index()].kind {
            FragKind::Cie { relative_at } => relative_at != 0,
            FragKind::Fde { .. } => false,
        },
        FragKind::Cie { .. } => false,
    }
}

/// The relocated fields of one record.
struct Fields<'c, 'a, 'b, 'link, const BE: bool, const EXTENDED: bool> {
    context: &'c FragContext<'a, 'b, 'link>,
    record: usize,
    frag: &'c Frag,
    obj: &'c ObjectFile<'link>,
    relas: Relocations<'c>,
    values: &'c [SymbolValue],
    symbol_flags: &'c [u8],
    /// The length of the input record.
    len: usize,
    /// The record before its relocations.
    bytes: &'c [u8],
    rewrite: Option<&'c bald_eh_frame_rewrite::Record>,
    frag_addr: u64,
}
/// What the relocations of a record store.
struct Stores<'c, 'a, 'b, 'link, const BE: bool, const EXTENDED: bool> {
    fields: Fields<'c, 'a, 'b, 'link, BE, EXTENDED>,
    last_kind: (u32, Option<Field>),
}
impl<const BE: bool, const EXTENDED: bool> Relocate for Stores<'_, '_, '_, '_, BE, EXTENDED> {
    type Error = Halt;

    // Part of the loop in `write_run`.
    #[inline(always)]
    fn store(&mut self, row: usize, out: &[u8]) -> Result<Store, Halt> {
        let fields = &self.fields;
        let layout = fields.context.layout;
        let rela = fields.relas.at(row);
        // A relocatable link neutralizes references from discarded
        // COMDAT copies with type zero, NONE on every supported ELF
        // architecture; skip it before classification and symbol indexing.
        let rtype = rela.rtype();
        if rtype == 0 {
            return Ok(Store::Nothing);
        }
        // Cache raw classification only: later GNU PIC conversion is fragment-specific.
        if self.last_kind.0 != rtype {
            self.last_kind = (rtype, eh_reloc_kind::<EXTENDED>(layout.arch, rtype, layout.lld));
        }
        let Some(kind) = self.last_kind.1 else {
            unclassified::<EXTENDED>(layout, fields.obj, fields.record, rtype)?;
            return Ok(Store::Nothing);
        };
        // A relocation can still overrun the end of its record; reject
        // anything that would write out of bounds.
        let Some(rel) =
            bald_output_eh_reloc::position(rela.r_offset, u64::from(fields.frag.in_off), kind.width(), fields.len)
        else {
            return Err(out_of_range(fields.obj));
        };
        let symbol = InputSymbolId::new(fields.frag.section.file(), SymbolId::from_u32(rela.sym()));
        if symbol.sym.index() >= fields.values.len() {
            return Err(past_symbols(fields.obj, symbol.sym.index()));
        }
        match kind {
            Field::Value(kind) => fields.value(kind, rel, symbol, &rela, out),
            Field::GotPc32 => {
                let rel = fields.moved(rel);
                let p = fields.frag_addr.wrapping_add(rel as u64);
                Ok(Store::Word(rel, got_slot(layout, fields.obj, p, symbol, &rela)?))
            }
        }
    }
}
impl<const BE: bool, const EXTENDED: bool> Fields<'_, '_, '_, '_, BE, EXTENDED> {
    /// Where the field at `rel` of the input record is in the output record.
    #[inline(always)]
    fn moved(&self, rel: usize) -> usize {
        match self.rewrite {
            Some(record) => record.offset(rel),
            None => rel,
        }
    }

    /// The kind of the field at `rel` of the input record in the output record. If the link gave
    /// it a relative encoding, also whether that is unsigned.
    #[inline(always)]
    fn converted(&self, kind: EhReloc, rel: usize) -> (EhReloc, Option<bool>) {
        let Some(record) = self.rewrite else {
            return (kind, None);
        };
        let arch = self.context.layout.arch;
        if !record.relative(rel) || !kind.absolute() || kind.width() != arch.word_size() as usize {
            return (kind, None);
        }
        let kind = match kind.width() {
            8 => EhReloc::Pc64,
            4 if arch.is_32bit() => EhReloc::PcWrap32,
            4 => EhReloc::Pc32,
            _ => EhReloc::Pc16,
        };
        (kind, Some(!record.signed))
    }

    /// What the field at `rel` of the input record holds.
    #[inline(always)]
    fn value(&self, kind: EhReloc, rel: usize, symbol: InputSymbolId, rela: &Rela, out: &[u8]) -> Result<Store, Halt> {
        let layout = self.context.layout;
        let (kind, relative) = self.converted(kind, rel);
        let rel = self.moved(rel);
        let si = symbol.sym.index();
        let Some(s) = self.values[si].get(self.symbol_flags[si]) else {
            return Err(undefined(self.obj));
        };
        if relative.is_none() && !layout.lld && layout.pic && dynamic(layout, self.obj, symbol, s, rela) {
            let (value, addend) = layout.section_target(self.obj, symbol, s, rela.r_addend)?;
            let value = value.wrapping_add_signed(addend);
            return Ok(if kind.width() == 8 { Store::Long(rel, value) } else { Store::Word(rel, value as u32) });
        }
        let p = self.frag_addr.wrapping_add(rel as u64);
        // An import has an address in the image only if the scan asked
        // for one (a canonical PLT entry, a copy); without it the field
        // would point at zero.
        if s == 0 && layout.imported(self.obj, symbol) {
            let (encoding, slot) = import(layout, self.obj, self.bytes, kind, rel, symbol, rela)?;
            // DW_EH_PE_indirect | pcrel | sdata8, preserving CIE size.
            return Ok(Store::Pointer { encoding: (encoding, 0x9c), value: (rel, slot.wrapping_sub(p)) });
        }
        let (s, a) = layout.section_target(self.obj, symbol, s, rela.r_addend)?;
        let kind = if layout.pic && kind.absolute() {
            in_pic(layout, self.obj, self.frag, kind, rel, symbol, rela)?
        } else {
            kind
        };
        let unsigned = matches!(relative, Some(true)) || EXTENDED && unsigned_start(self.frag, kind, rel);
        if let Some(store) = kind.store(rel, s, a, p, unsigned) {
            return Ok(store);
        }
        // riscv in-place label-difference arithmetic (ADD/SUB/SET at a
        // byte width; SET6/SUB6 touch only the low 6 bits).
        if let EhReloc::Rv(kind, w) = kind {
            let w = w as usize;
            let held = bald_elf_byteorder::read(out, rel, w, BE).unwrap_or(0);
            return Ok(label_difference(kind, w, rel, held, s.wrapping_add_signed(a)));
        }
        Err(range_error(layout.arch, self.obj, rela).into())
    }
}

/// What a relocation that is not in the table of `eh_reloc_kind` does.
#[cold]
fn unclassified<const EXTENDED: bool>(
    layout: &EhLayout<'_, '_>,
    obj: &ObjectFile<'_>,
    record: usize,
    rtype: u32,
) -> Result<(), Halt> {
    // `as --relax` marks alignment and labels here too (C++ from
    // `sh4-linux-gnu-gcc -mrelax`); a marker holds no value.
    if matches!(layout.arch, Arch::Sh4 | Arch::Sh4Be) && bald_elf_sh4::relaxation_marker(rtype) {
        return Ok(());
    }
    // The caller renders this record again, from its input, and all after it.
    if !EXTENDED && extended(layout.arch, rtype, layout.lld) {
        return Err(Halt::Extend(record));
    }
    Err(Halt::Failed(bald_error::unsupported(format!(
        "{}: unsupported relocation {} in .eh_frame",
        obj.name,
        bald_elf_reloc_names::rtype_name(layout.arch, rtype)
    ))))
}

#[cold]
fn out_of_range(obj: &ObjectFile<'_>) -> Halt {
    let text = format!("{}: .eh_frame relocation offset out of range", obj.name);
    Halt::Failed(bald_error::message(bald_error_core::ErrorKind::InvalidInput, text).into_anyhow())
}

#[cold]
fn past_symbols(obj: &ObjectFile<'_>, symbol: usize) -> Halt {
    let text = format!("{}: an .eh_frame relocation names symbol {symbol}, past its symbol table", obj.name);
    Halt::Failed(bald_error::message(bald_error_core::ErrorKind::InvalidInput, text).into_anyhow())
}

#[cold]
fn undefined(obj: &ObjectFile<'_>) -> Halt {
    Halt::Failed(bald_error::resolution(format!("{}: undefined symbol in .eh_frame relocation", obj.name)))
}

/// The distance to the symbol's GOT slot from the field at address `p`.
#[cold]
fn got_slot(
    layout: &EhLayout<'_, '_>,
    obj: &ObjectFile<'_>,
    p: u64,
    symbol: InputSymbolId,
    rela: &Rela,
) -> Result<u32, Halt> {
    let target = bald_reloc::got_target(obj, layout.resolution, symbol)?;
    let slot = layout.got_addr.wrapping_add(layout.got.offset_of(bald_got_key::GotEntry::Addr(target))?);
    let value = slot.wrapping_add_signed(rela.r_addend).wrapping_sub(p) as i64;
    match signed32(value) {
        Some(value) => Ok(value),
        None => Err(range_error(layout.arch, obj, rela).into()),
    }
}

/// Whether GNU ld leaves the field to the dynamic loader, for a symbol with value `s`.
#[inline]
fn dynamic(layout: &EhLayout<'_, '_>, obj: &ObjectFile<'_>, symbol: InputSymbolId, s: u64, rela: &Rela) -> bool {
    bald_eh_frame_policy::absolute_cfi(obj.e_machine, rela.rtype())
        && !(layout.arch.is_ppc64() && s == 0 && layout.imported(obj, symbol))
}

/// The field at `rel` of `record` names an import without an address: only a personality can go
/// through the GOT. The result is where `record` says how the field is encoded, and the GOT slot.
#[cold]
fn import(
    layout: &EhLayout<'_, '_>,
    obj: &ObjectFile<'_>,
    record: &[u8],
    kind: EhReloc,
    rel: usize,
    symbol: InputSymbolId,
    rela: &Rela,
) -> Result<(usize, u64), Halt> {
    let si = symbol.sym.index();
    if layout.arch.is_ppc64()
        && matches!(kind, EhReloc::Abs64)
        && let Some((encoding, pointer)) = bald_eh_personality::absolute(record)
        && pointer == rel
    {
        let global = layout.resolution.file_globals[symbol.file.index()][si - obj.first_global];
        let target = bald_got_key::GotTarget::Global(global);
        let slot = layout.got_addr + layout.got.address_offset(target, rela.r_addend)?;
        return Ok((encoding, slot));
    }
    Err(Halt::Failed(bald_error::internal(format!(
        "internal error: {}: .eh_frame refers to `{}`, which a shared library \
         defines, and the link gave it no address",
        obj.name,
        obj.sym_display_name(si)
    ))))
}

/// The kind of an absolute field in a PIC image, if it may be there.
// The scan refused globals that an absolute field cannot hold, since
// nothing relocates .eh_frame; locals are left to here, where every
// field is classified anyway.
#[inline]
fn in_pic(
    layout: &EhLayout<'_, '_>,
    obj: &ObjectFile<'_>,
    frag: &Frag,
    kind: EhReloc,
    rel: usize,
    symbol: InputSymbolId,
    rela: &Rela,
) -> Result<EhReloc, Halt> {
    if rel == 8 && relative_fde(layout.eh, frag) {
        return Ok(if kind.width() == 8 { EhReloc::Pc64 } else { EhReloc::PcWrap32 });
    }
    if symbol.sym.index() < obj.first_global || !layout.lld {
        absolute_in_pic(layout.arch, obj, rela)?;
    }
    Ok(kind)
}

/// Whether only the extended relocations of `eh_reloc_kind` have `rtype`.
fn extended(arch: Arch, rtype: u32, lld: bool) -> bool {
    arch == Arch::X86_64
        && (rtype == bald_elf_types::R_X86_64_PC16 || rtype == bald_elf_types::R_X86_64_GOTPCREL && !lld)
}

/// Whether the field is an FDE's start in the encoding `udata2 | pcrel`, which only the
/// extended relocations have.
#[inline]
fn unsigned_start(frag: &Frag, kind: EhReloc, rel: usize) -> bool {
    matches!(kind, EhReloc::Pc16) && rel == 8 && matches!(frag.kind, FragKind::Fde { pc_enc: 0x12, .. })
}

/// What a field of `width` bytes that `held` a value holds after one part of a label difference.
#[inline(always)]
fn label_difference(kind: RvKind, width: usize, rel: usize, held: u64, v: u64) -> Store {
    let value = match kind {
        RvKind::Add => held.wrapping_add(v),
        RvKind::Sub => held.wrapping_sub(v),
        RvKind::Set => v,
        RvKind::Set6 => (held & !0x3f) | (v & 0x3f),
        RvKind::Sub6 => (held & !0x3f) | (held.wrapping_sub(v) & 0x3f),
        RvKind::Add6 => (held & !0x3f) | (held.wrapping_add(v) & 0x3f),
    };
    match width {
        1 => Store::Byte(rel, value as u8),
        2 => Store::Half(rel, value as u16),
        4 => Store::Word(rel, value as u32),
        _ => Store::Long(rel, value),
    }
}
impl<const BE: bool, const REPLAY: bool, const EXTENDED: bool> Render
    for Renderer<'_, '_, '_, '_, BE, REPLAY, EXTENDED>
{
    type Error = Halt;

    fn clear(gap: &mut [u8]) {
        clear_gap(gap);
    }

    // Part of the loop in `write_run`, which is its only caller for a link.
    #[inline(always)]
    fn render(&mut self, record: usize, out: &mut [u8]) -> Result<(), Halt> {
        let context = self.context;
        let layout = context.layout;
        let frag = &self.frags[record];
        self.enter(frag.section)?;
        let Some(section) = &self.section else {
            return Err(Halt::Failed(literal("internal .eh_frame record without a section")));
        };
        let relas = section.relas.view();
        let original = &section.bytes[frag.in_off as usize..(frag.in_off + frag.len) as usize];
        let rewrite = rewritten::<EXTENDED>(layout.eh, frag);
        let bytes = contents(rewrite, original);
        let frag_addr = context.osec.addr + layout.eh.base + frag.out_off;
        let start = u64::from(frag.in_off);
        let (first_rela, next_rela) =
            self.cursor.take(&bald_eh_frame::RelocOffsets(relas), start, start + u64::from(frag.len));
        let relas = relas.slice(first_rela..next_rela);
        let fields = Fields::<BE, EXTENDED> {
            context,
            record,
            frag,
            obj: section.obj,
            relas,
            values: section.values,
            symbol_flags: section.symbol_flags,
            len: original.len(),
            bytes,
            rewrite,
            frag_addr,
        };
        let mut stores = Stores { fields, last_kind: self.last_kind };
        let encoding = relative_encoding(frag, section.obj.elf32);
        stores::relocate::<BE, _>(&mut stores, 0, relas.len(), bytes, encoding, out)?;
        self.last_kind = stores.last_kind;
        if let Some(converted) = rewrite {
            relative_fields::<BE>(converted, relas, frag, frag_addr, out)?;
        }
        if let FragKind::Fde { cie, pc_enc } = frag.kind {
            let fde = Fde { obj: section.obj, relas, frag, pc_enc, addr: frag_addr, copied: rewrite.is_none() };
            fde.finish::<BE, REPLAY>(context, cie.index(), self.collect_fdes, &mut self.written, out)?;
        }
        Ok(())
    }
}

/// The byte of a CIE that says how pointers are encoded, and its new value, if the link made
/// them relative.
#[inline(always)]
fn relative_encoding(frag: &Frag, elf32: bool) -> Option<(usize, u8)> {
    match frag.kind {
        FragKind::Cie { relative_at: at @ 1.. } => Some((at as usize, if elf32 { 0x1b } else { 0x1c })),
        FragKind::Cie { relative_at: 0 } | FragKind::Fde { .. } => None,
    }
}

impl<'a, 'link> FragContext<'a, '_, 'link> {
    /// Look up what the records of an input section need.
    fn open(&self, id: InputSectionId) -> Result<InputFrames<'a, 'link>> {
        let layout = self.layout;
        let file = id.file().index();
        let obj = self.files[file];
        let shndx = id.section().index();
        let relas = if layout.eh.unsorted.binary_search(&id).is_ok() {
            SectionRelocations::Sorted(bald_eh_frame::sorted_relas(obj, shndx)?)
        } else {
            SectionRelocations::Borrowed(obj.relas_for(shndx)?)
        };
        Ok(InputFrames {
            id,
            obj,
            bytes: obj.section_bytes(shndx)?,
            relas,
            values: layout.values[file],
            symbol_flags: layout.symbol_flags[file],
        })
    }
}

/// An FDE whose fields are relocated.
struct Fde<'c, 'link> {
    obj: &'c ObjectFile<'link>,
    relas: Relocations<'c>,
    frag: &'c Frag,
    pc_enc: u8,
    addr: u64,
    /// The record has the bytes of its input.
    copied: bool,
}
impl Fde<'_, '_> {
    /// Point the FDE to its CIE, and collect its row of the table.
    #[inline(always)]
    fn finish<const BE: bool, const REPLAY: bool>(
        &self,
        context: &FragContext<'_, '_, '_>,
        cie: usize,
        collect: bool,
        written: &mut WrittenRun,
        out: &mut [u8],
    ) -> Result<()> {
        let layout = context.layout;
        // Rewrite the CIE pointer: distance from this field back to the
        // (possibly deduplicated, relocated) owning CIE.
        let cie_addr = context.osec.addr + layout.eh.base + layout.eh.frags[cie].out_off;
        let Some(delta) = bald_output_eh_reloc::cie_pointer(self.addr, cie_addr) else {
            return Err(missing("FDE CIE pointer exceeds its 32-bit field"));
        };
        stores::link::<BE>(out, delta);
        if let Some(pc) = self.row::<BE>(layout, collect, out)? {
            written.fdes.push((pc, self.addr));
            if REPLAY && !layout.lld {
                written.ranges.push(self.range::<BE>(layout.arch, out)?);
            }
        }
        self.record(context, written);
        Ok(())
    }

    /// Take deleted code from the range of the FDE. The result is the address for its row of the table.
    #[inline(always)]
    fn row<const BE: bool>(&self, layout: &EhLayout<'_, '_>, collect: bool, out: &mut [u8]) -> Result<Option<u64>> {
        // LLD only needs pc_begin for the header. Without it the CIE may
        // have an unknown augmentation. Keep GNU's validation unchanged.
        let location = if collect || !layout.lld { self.location::<BE>(layout.arch, out)? } else { None };
        // Omit empty ranges, as GNU ld does: LLD's one row per address
        // could name one in place of the function that starts there, whose
        // exceptions then end the program.
        if layout.arch == Arch::X86_64
            && !layout.deletions.is_empty()
            && shorten(layout.deletions, self.obj, self.relas, self.frag, self.pc_enc, out)?
        {
            return Ok(None);
        }
        Ok(if collect { location } else { None })
    }

    /// Record where the FDE is, for an incremental link.
    #[inline(always)]
    fn record(&self, context: &FragContext<'_, '_, '_>, written: &mut WrittenRun) {
        if context.recording && self.copied {
            let offset = context.osec.offset + context.layout.eh.base + self.frag.out_off;
            written.slots.push((self.frag.section.file().index(), FdeOutputSlot::new(self.frag.in_off, offset)));
        }
    }

    /// The address of the function, unless its range is empty.
    #[inline(always)]
    fn location<const BE: bool>(&self, arch: Arch, out: &[u8]) -> Result<Option<u64>> {
        let word = arch.word_size() as usize;
        match bald_eh_frame_pc_begin::decode_pc_begin_in(&out[8..], self.pc_enc, self.addr + 8, word, BE) {
            Ok((pc, false)) => Ok(Some(pc)),
            Ok((_, true)) => Ok(None),
            Err(error) => Err(context_error(error, format!("{}: bad FDE", self.obj.name))),
        }
    }

    /// The bytes of code that the FDE describes.
    fn range<const BE: bool>(&self, arch: Arch, out: &[u8]) -> Result<u64> {
        let width = match self.pc_enc & 15 {
            0 | 8 => arch.word_size() as usize,
            2 | 10 => 2,
            3 | 11 => 4,
            _ => 8,
        };
        bald_elf_byteorder::read(out, 8 + width, width, BE).ok_or_else(|| missing("truncated FDE range"))
    }
}

/// Write the records of one run, which has all of their bytes, from offset
/// `base` of the section.
#[inline(never)]
fn write_run<const BE: bool, const CLEAR: bool, const EXTENDED: bool>(
    context: &FragContext<'_, '_, '_>,
    frags: &[Frag],
    first: usize,
    base: usize,
    run: &mut [u8],
) -> Result<WrittenRun> {
    let mut renderer = Renderer::<BE, false, EXTENDED>::new(context, frags);
    let records = Written::<EXTENDED> { eh: context.layout.eh, frags };
    match bald_eh_frame_runs::fill::<CLEAR, _, _>(&records, &mut renderer, first, frags.len(), base, run) {
        Ok(()) => Ok(renderer.written),
        Err(Fault::Before) => Err(missing(".eh_frame record precedes its output run")),
        Err(Fault::Beyond) => Err(missing(".eh_frame record exceeds its output run")),
        Err(Fault::Render(Halt::Failed(error))) => Err(error),
        Err(Fault::Render(Halt::Extend(record))) => {
            write_extended::<BE, CLEAR>(context, frags, record, base, run, renderer.written)
        }
    }
}

/// The records before `record` and their table rows are final.
#[cold]
#[inline(never)]
fn write_extended<const BE: bool, const CLEAR: bool>(
    context: &FragContext<'_, '_, '_>,
    frags: &[Frag],
    record: usize,
    base: usize,
    run: &mut [u8],
    mut written: WrittenRun,
) -> Result<WrittenRun> {
    let start = frags[record].out_off as usize;
    let mut tail = write_run::<BE, CLEAR, true>(context, frags, record, start, &mut run[start - base..])?;
    written.fdes.append(&mut tail.fdes);
    written.slots.append(&mut tail.slots);
    Ok(written)
}

#[inline]
/// Write the records `frags`, which have all bytes of `run`, from offset `base` of the section.
/// With `CLEAR`, all other bytes of `run` become zero.
fn write_mapped<const BE: bool, const CLEAR: bool>(
    context: &FragContext<'_, '_, '_>,
    frags: &[Frag],
    base: usize,
    run: &mut [u8],
) -> Result<WrittenRun> {
    if context.layout.eh.header_proof.as_ref().is_some_and(|p| p.rewrites.is_some()) {
        write_run::<BE, CLEAR, true>(context, frags, 0, base, run)
    } else {
        write_run::<BE, CLEAR, false>(context, frags, 0, base, run)
    }
}

/// Render each FDE alone in `scratch`, only for its table row.
#[cold]
pub fn replay<const BE: bool>(
    context: &FragContext<'_, '_, '_>,
    frags: &[Frag],
    scratch: &mut [u8],
) -> Result<WrittenRun> {
    let mut renderer = Renderer::<BE, true, true>::new(context, frags);
    for (record, frag) in frags.iter().enumerate() {
        if matches!(frag.kind, FragKind::Fde { .. }) {
            let bytes = &mut scratch[..context.layout.eh.output_len(frag) as usize];
            match renderer.render(record, bytes) {
                Ok(()) => {}
                Err(Halt::Failed(error)) => return Err(error),
                Err(Halt::Extend(_)) => return Err(literal("internal .eh_frame extension dispatch mismatch")),
            }
        }
    }
    Ok(renderer.written)
}

/// Where the records of an output `.eh_frame` go.
/// `REWRITTEN`: some records may have other bytes than their input.
struct Written<'a, const REWRITTEN: bool> {
    pub eh: &'a EhFrames,
    pub frags: &'a [Frag],
}
impl<const REWRITTEN: bool> Records for Written<'_, REWRITTEN> {
    #[inline]
    fn count(&self) -> usize {
        self.frags.len()
    }
    #[inline]
    fn span(&self, record: usize) -> (u64, u64) {
        let frag = &self.frags[record];
        (frag.out_off, if REWRITTEN { self.eh.output_len(frag) } else { u64::from(frag.len) })
    }
}
