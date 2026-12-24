use anyhow::Result;
use bald_binary_write::signed32;
use bald_eh_frame_hdr::Far;
use bald_eh_frame_policy::errors::{absolute_in_pic, range_error};
use bald_eh_frame_runs::relocs::Cursor;
use bald_eh_frame_runs::stores::{self, Relocate, Store};
use bald_eh_frame_runs::{Fault, Records, Render, in_order};
use bald_elf_abi::Rela;
use bald_elf_types::Arch;
use bald_error::implementation::anyhow_context_message as context_error;
use bald_error::implementation::{integer_context as integer, literal, message, missing};
use bald_input_cache_state as cache;
use bald_input_cache_types::FdeOutputSlot;
use bald_input_types::{FileRef, InputSectionId, InputSymbolId, ObjectFile, SymbolId, SymbolValue};
use bald_layout_merge_types::{FragMap, OutputSection, OutputSectionId};
use bald_layout_placement::{MERGE_SEC, Placement};
use bald_layout_script_types::{EhFrames, Frag, FragKind};
use bald_layout_types::Layout;
use bald_output_compare::scratch::clear_gap;
use bald_output_eh_reloc::{EhReloc, Field, RvKind, kind as eh_reloc_kind};
use bald_par::Par;
use bald_parallel_write::image::ImageMut;
use bald_reloc_records::Relocations;
use bald_reloc_scan::GF_DYNAMIC;
use bald_resolve_types::Resolution;
use rayon::prelude::*;
#[derive(Clone, Copy)]
struct FrameSections {
    frame: OutputSectionId,
    header: Option<OutputSectionId>,
}

#[derive(Clone, Copy)]
pub struct EhLayout<'a, 'link> {
    arch: Arch,
    lld: bool,
    outsecs: &'a [OutputSection],
    sections: Option<FrameSections>,
    eh: &'a EhFrames,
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
        id.sym
            .index()
            .checked_sub(obj.first_global)
            .and_then(|index| self.resolution.file_globals[id.file.index()].get(index))
            .is_some_and(|g| self.global_flags[g.index()] & GF_DYNAMIC != 0)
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
struct FragContext<'a, 'b, 'link> {
    files: &'a [FileRef<'link>],
    layout: &'a EhLayout<'b, 'link>,
    osec: &'a OutputSection,
    recording: bool,
}
struct WrittenRun {
    fdes: Vec<(u64, u64)>,
    // Only the cold GNU header-validation replay needs complete ranges.
    ranges: Vec<u64>,
    slots: Vec<(usize, FdeOutputSlot)>,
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
        let indexed = !layout.lld || layout.eh.table != bald_eh_frame_policy::Table::Omit;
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
    last_kind: &'c mut (u32, Option<Field>),
}
impl<const BE: bool, const EXTENDED: bool> Relocate for Fields<'_, '_, '_, '_, BE, EXTENDED> {
    type Error = Halt;

    // Part of the loop in `write_run`.
    #[inline(always)]
    fn store(&mut self, row: usize, out: &[u8]) -> Result<Store, Halt> {
        let Self { frag, obj, bytes, values, symbol_flags, rewrite, frag_addr, .. } = *self;
        let layout = self.context.layout;
        let rela = self.relas.at(row);
        // A relocatable link neutralizes references from discarded
        // COMDAT copies with type zero, NONE on every supported ELF
        // architecture; skip it before classification and symbol indexing.
        let rtype = rela.rtype();
        if rtype == 0 {
            return Ok(Store::Nothing);
        }
        // Cache raw classification only: later GNU PIC conversion is fragment-specific.
        if self.last_kind.0 != rtype {
            *self.last_kind = (rtype, eh_reloc_kind::<EXTENDED>(layout.arch, rtype, layout.lld));
        }
        let Some(kind) = self.last_kind.1 else {
            // `as --relax` marks alignment and labels here too (C++ from
            // `sh4-linux-gnu-gcc -mrelax`); a marker holds no value.
            if matches!(layout.arch, Arch::Sh4 | Arch::Sh4Be) && bald_elf_sh4::relaxation_marker(rtype) {
                return Ok(Store::Nothing);
            }
            // The caller renders this record again, from its input, and all after it.
            if !EXTENDED
                && layout.arch == Arch::X86_64
                && (rtype == bald_elf_types::R_X86_64_PC16 || rtype == bald_elf_types::R_X86_64_GOTPCREL && !layout.lld)
            {
                return Err(Halt::Extend(self.record));
            }
            return Err(Halt::Failed(bald_error::unsupported(format!(
                "{}: unsupported relocation {} in .eh_frame",
                obj.name,
                bald_elf_reloc_names::rtype_name(layout.arch, rela.rtype())
            ))));
        };
        // A relocation can still overrun the end of its record; reject
        // anything that would write out of bounds.
        let rel = match rela.r_offset.checked_sub(frag.in_off as u64) {
            Some(r) if (r as usize) + kind.width() <= self.len => r as usize,
            _ => {
                return Err(Halt::Failed(
                    bald_error::message(
                        bald_error_core::ErrorKind::InvalidInput,
                        format!("{}: .eh_frame relocation offset out of range", obj.name),
                    )
                    .into_anyhow(),
                ));
            }
        };
        let original_rel = rel;
        let rel = rewrite.map_or(rel, |r| r.offset(rel));
        let symbol = InputSymbolId::new(frag.section.file(), SymbolId::from_u32(rela.sym()));
        let si = symbol.sym.index();
        if si >= values.len() {
            return Err(Halt::Failed(
                bald_error::message(
                    bald_error_core::ErrorKind::InvalidInput,
                    format!("{}: an .eh_frame relocation names symbol {si}, past its symbol table", obj.name),
                )
                .into_anyhow(),
            ));
        }
        let Field::Value(mut kind) = kind else {
            let p = frag_addr.wrapping_add(rel as u64);
            let target = bald_reloc::got_target(obj, layout.resolution, symbol)?;
            let slot = layout.got_addr.wrapping_add(layout.got.offset_of(bald_got_key::GotEntry::Addr(target))?);
            let value = slot.wrapping_add_signed(rela.r_addend).wrapping_sub(p) as i64;
            return Ok(Store::Word(rel, signed32(value).ok_or_else(|| range_error(layout.arch, obj, &rela))?));
        };
        let converted = rewrite.is_some_and(|r| r.relative(original_rel))
            && kind.absolute()
            && kind.width() == layout.arch.word_size() as usize;
        let unsigned = converted && rewrite.is_some_and(|r| !r.signed);
        if converted {
            kind = match kind.width() {
                8 => EhReloc::Pc64,
                4 if layout.arch.is_32bit() => EhReloc::PcWrap32,
                4 => EhReloc::Pc32,
                _ => EhReloc::Pc16,
            };
        }
        let s = values[si]
            .get(symbol_flags[si])
            .ok_or_else(|| bald_error::resolution(format!("{}: undefined symbol in .eh_frame relocation", obj.name)))?;
        if !converted
            && !layout.lld
            && layout.pic
            && bald_eh_frame_policy::absolute_cfi(obj.e_machine, rela.rtype())
            && !(layout.arch.is_ppc64() && s == 0 && layout.imported(obj, symbol))
        {
            let (value, addend) = layout.section_target(obj, symbol, s, rela.r_addend)?;
            let value = value.wrapping_add_signed(addend);
            return Ok(if kind.width() == 8 { Store::Long(rel, value) } else { Store::Word(rel, value as u32) });
        }
        // An import has an address in the image only if the scan asked
        // for one (a canonical PLT entry, a copy); without it the field
        // would point at zero.
        if s == 0 && layout.imported(obj, symbol) {
            if layout.arch.is_ppc64()
                && matches!(kind, EhReloc::Abs64)
                && let Some((encoding, pointer)) = bald_eh_personality::absolute(bytes)
                && pointer == rel
            {
                let global = layout.resolution.file_globals[frag.section.file().index()][si - obj.first_global];
                let target = bald_got_key::GotTarget::Global(global);
                let slot = layout.got_addr + layout.got.address_offset(target, rela.r_addend)?;
                // DW_EH_PE_indirect | pcrel | sdata8, preserving CIE size.
                return Ok(Store::Pointer {
                    encoding: (encoding, 0x9c),
                    value: (rel, slot.wrapping_sub(frag_addr + rel as u64)),
                });
            }
            return Err(Halt::Failed(bald_error::internal(format!(
                "internal error: {}: .eh_frame refers to `{}`, which a shared library \
                 defines, and the link gave it no address",
                obj.name,
                obj.sym_display_name(si)
            ))));
        }
        let (s, a) = layout.section_target(obj, symbol, s, rela.r_addend)?;
        let p = frag_addr.wrapping_add(rel as u64);
        // The scan refused globals an absolute field cannot hold in a
        // PIC image, where nothing relocates .eh_frame; locals are left
        // to here, where every field is classified anyway.
        if kind.absolute() && layout.pic {
            let converted = rel == 8
                && matches!(frag.kind, FragKind::Fde { cie, .. }
                if matches!(layout.eh.frags[cie.index()].kind, FragKind::Cie { relative_at: 1.. }));
            if converted {
                kind = if kind.width() == 8 { EhReloc::Pc64 } else { EhReloc::PcWrap32 };
            } else if si < obj.first_global || !layout.lld {
                absolute_in_pic(layout.arch, obj, &rela)?;
            }
        }
        // Naming the common kinds again lets the compiler choose once
        // for both the value and the store.
        let value =
            |kind: EhReloc, unsigned| kind.value(s, a, p, unsigned).ok_or_else(|| range_error(layout.arch, obj, &rela));
        Ok(match kind {
            EhReloc::Abs64 => Store::Long(rel, value(EhReloc::Abs64, false)?),
            EhReloc::Pc64 => Store::Long(rel, value(EhReloc::Pc64, false)?),
            EhReloc::Pc32 => Store::Word(rel, value(EhReloc::Pc32, unsigned)? as u32),
            EhReloc::Pc16 => {
                if !EXTENDED {
                    return Err(Halt::Failed(literal("internal .eh_frame extension dispatch mismatch")));
                }
                let unsigned = unsigned || rel == 8 && matches!(frag.kind, FragKind::Fde { pc_enc: 0x12, .. });
                Store::Half(rel, value(EhReloc::Pc16, unsigned)? as u16)
            }
            EhReloc::Abs16 => Store::Half(rel, value(EhReloc::Abs16, false)? as u16),
            EhReloc::PcWrap32 | EhReloc::Unsigned32 | EhReloc::Abs32S | EhReloc::Abs32 | EhReloc::Wrap32 => {
                Store::Word(rel, value(kind, false)? as u32)
            }
            // riscv in-place label-difference arithmetic (ADD/SUB/SET at a
            // byte width; SET6/SUB6 touch only the low 6 bits).
            EhReloc::Rv(kind, w) => {
                let v = s.wrapping_add_signed(a);
                let cur = bald_elf_byteorder::read(out, rel, w, BE).unwrap_or(0);
                let res = match kind {
                    RvKind::Add => cur.wrapping_add(v),
                    RvKind::Sub => cur.wrapping_sub(v),
                    RvKind::Set => v,
                    RvKind::Set6 => (cur & !0x3f) | (v & 0x3f),
                    RvKind::Sub6 => (cur & !0x3f) | (cur.wrapping_sub(v) & 0x3f),
                    RvKind::Add6 => (cur & !0x3f) | (cur.wrapping_add(v) & 0x3f),
                };
                match w {
                    1 => Store::Byte(rel, res as u8),
                    2 => Store::Half(rel, res as u16),
                    4 => Store::Word(rel, res as u32),
                    _ => Store::Long(rel, res),
                }
            }
        })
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
        let FragContext { files, layout, osec, recording } = *self.context;
        let collect_fdes = self.collect_fdes;
        let frag = &self.frags[record];
        if self.section.as_ref().is_none_or(|section| section.id != frag.section) {
            let file = frag.section.file().index();
            let obj = files[file];
            let shndx = frag.section.section().index();
            let relas = if layout.eh.unsorted.binary_search(&frag.section).is_ok() {
                SectionRelocations::Sorted(bald_eh_frame::sorted_relas(obj, shndx)?)
            } else {
                SectionRelocations::Borrowed(obj.relas_for(shndx)?)
            };
            self.section = Some(InputFrames {
                id: frag.section,
                obj,
                bytes: obj.section_bytes(shndx)?,
                relas,
                values: layout.values[file],
                symbol_flags: layout.symbol_flags[file],
            });
            self.cursor = Cursor::default();
        }
        let Some(InputFrames { obj, bytes, relas, values, symbol_flags, .. }) = &self.section else {
            return Err(Halt::Failed(literal("internal .eh_frame record without a section")));
        };
        let (obj, relas) = (*obj, relas.view());
        let original = &bytes[frag.in_off as usize..(frag.in_off + frag.len) as usize];
        let rewrite = if EXTENDED { layout.eh.rewrite_record(frag.out_off) } else { None };
        let bytes = rewrite.map_or(original, |r| r.bytes.as_slice());
        let frag_addr = osec.addr + layout.eh.base + frag.out_off;
        let start = u64::from(frag.in_off);
        let (first_rela, next_rela) =
            self.cursor.take(&bald_eh_frame::RelocOffsets(relas), start, start + u64::from(frag.len));
        let fragment_relas = relas.slice(first_rela..next_rela);
        let mut fields = Fields::<BE, EXTENDED> {
            context: self.context,
            record,
            frag,
            obj,
            relas: fragment_relas,
            values,
            symbol_flags,
            len: original.len(),
            bytes,
            rewrite,
            frag_addr,
            last_kind: &mut self.last_kind,
        };
        let encoding = match frag.kind {
            FragKind::Cie { relative_at: at @ 1.. } => Some((at as usize, if obj.elf32 { 0x1b } else { 0x1c })),
            FragKind::Cie { relative_at: 0 } | FragKind::Fde { .. } => None,
        };
        stores::relocate::<BE, _>(&mut fields, 0, fragment_relas.len(), bytes, encoding, out)?;
        if let Some(converted) = rewrite {
            for &input in &converted.fields {
                if fragment_relas.iter().any(|r| r.r_offset == u64::from(frag.in_off) + input as u64 && r.rtype() != 0)
                {
                    continue;
                }
                let field = converted.offset(input);
                let value = bald_elf_byteorder::read(out, field, converted.width, BE)
                    .ok_or_else(|| missing("converted EH pointer exceeds its record"))?;
                if value != 0 || input == 8 {
                    bald_elf_byteorder::write(
                        out,
                        field,
                        converted.width,
                        BE,
                        value.wrapping_sub(frag_addr + field as u64),
                    );
                }
            }
        }
        if let bald_layout_script_types::FragKind::Fde { cie, pc_enc } = frag.kind {
            // Rewrite the CIE pointer: distance from this field back to the
            // (possibly deduplicated, relocated) owning CIE.
            let cie_addr = osec.addr + layout.eh.base + layout.eh.frags[cie.index()].out_off;
            let delta = bald_output_eh_reloc::cie_pointer(frag_addr, cie_addr)
                .ok_or_else(|| missing("FDE CIE pointer exceeds its 32-bit field"))?;
            stores::link::<BE>(out, delta);

            // LLD only needs pc_begin for the header. Without it the CIE may
            // have an unknown augmentation. Keep GNU's validation unchanged.
            let location = if collect_fdes || !layout.lld {
                let fields = &out[8..];
                let word = layout.arch.word_size() as usize;
                Some(
                    bald_eh_frame_pc_begin::decode_pc_begin_in(fields, pc_enc, frag_addr + 8, word, BE)
                        .map_err(|e| context_error(e, format!("{}: bad FDE", obj.name)))?,
                )
            } else {
                None
            };
            let mut empty_fde = false;
            // x86 basic-block relaxation removes only a tail jump. Its FDE
            // range is a constant (unlike RISC-V label-difference relocations).
            if layout.arch == Arch::X86_64 && !layout.deletions.is_empty() {
                for rela in fragment_relas {
                    if rela.r_offset != u64::from(frag.in_off) + 8 {
                        continue;
                    }
                    let symbol = &obj.symbols[rela.sym() as usize];
                    let Some(section) = obj.sym_real_section(rela.sym() as usize) else {
                        continue;
                    };
                    let id = bald_input_types::InputSectionId::new(frag.section.file(), section);
                    if layout.deletions.section(id).is_none() {
                        continue;
                    }
                    let width = match pc_enc & 0x0f {
                        0 | 4 | 12 => 8,
                        3 | 11 => 4,
                        2 | 10 => 2,
                        _ => {
                            return Err(Halt::Failed(literal(
                                "unsupported FDE range encoding for basic-block relaxation",
                            )));
                        }
                    };
                    let start = symbol.st_value.wrapping_add_signed(rela.r_addend);
                    let range = out.get_mut(8 + width..8 + 2 * width).ok_or_else(|| missing("truncated FDE range"))?;
                    let mut raw = [0u8; 8];
                    raw[..width].copy_from_slice(range);
                    let size = layout.deletions.remap_size(id, start, u64::from_le_bytes(raw));
                    range.copy_from_slice(&size.to_le_bytes()[..width]);
                    empty_fde = size == 0 && u64::from_le_bytes(raw) != 0;
                    break;
                }
            }
            // Omit empty ranges, as GNU ld does: LLD's one row per address
            // could name one in place of the function that starts there, whose
            // exceptions then end the program.
            if collect_fdes
                && !empty_fde
                && let Some((pc, false)) = location
            {
                self.written.fdes.push((pc, frag_addr));
                if REPLAY && !layout.lld {
                    let width = match pc_enc & 15 {
                        0 | 8 => layout.arch.word_size() as usize,
                        2 | 10 => 2,
                        3 | 11 => 4,
                        _ => 8,
                    };
                    self.written.ranges.push(
                        bald_elf_byteorder::read(out, 8 + width, width, BE)
                            .ok_or_else(|| missing("truncated FDE range"))?,
                    );
                }
            }
            if recording && rewrite.is_none() {
                self.written.slots.push((
                    frag.section.file().index(),
                    FdeOutputSlot::new(frag.in_off, osec.offset + layout.eh.base + frag.out_off),
                ));
            }
        }
        Ok(())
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
fn replay<const BE: bool>(context: &FragContext<'_, '_, '_>, frags: &[Frag], scratch: &mut [u8]) -> Result<WrittenRun> {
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

/// A `row` for each FDE's location and size, in record order. The sizes,
/// which only GNU validates for overlap, are zero for lld. Reuses the actual
/// record relocator, for address-dependent header planning. The scratch
/// allocation is bounded by the largest FDE, never the image.
#[cold]
pub fn fde_rows<'link, T: Send>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    layout: EhLayout<'_, 'link>,
    row: impl Fn(u64, u64) -> T + Sync,
) -> Result<Vec<T>> {
    let Some(FrameSections { frame: section, .. }) = layout.sections else {
        return Ok(Vec::new());
    };
    let osec = &layout.outsecs[section];
    let context = FragContext { files, layout: &layout, osec, recording: false };
    // Replay renders each FDE alone in scratch, so runs of records are
    // independent; their results concatenate in record order.
    const RUN: usize = 4096;
    let runs: Vec<&[Frag]> = if rayon::current_num_threads() > 1 && layout.eh.frags.len() > RUN {
        layout.eh.frags.chunks(RUN).collect()
    } else {
        vec![&layout.eh.frags[..]]
    };
    let written = {
        par.into_iter(runs)
            .map(|frags| -> Result<Vec<T>> {
                let largest = (frags.iter())
                    .filter(|frag| matches!(frag.kind, FragKind::Fde { .. }))
                    .map(|frag| layout.eh.output_len(frag) as usize)
                    .max()
                    .unwrap_or(0);
                let mut scratch = vec![0; largest];
                let run = if layout.arch.big_endian() {
                    replay::<true>(&context, frags, &mut scratch)
                } else {
                    replay::<false>(&context, frags, &mut scratch)
                }?;
                let sizes = run.ranges.into_iter().chain(std::iter::repeat(0));
                Ok(run.fdes.into_iter().zip(sizes).map(|((pc, _), size)| row(pc, size)).collect())
            })
            .collect::<Result<Vec<_>>>()
    }?;
    let mut rows = bald_parallel_write::par_flatten(par, written);
    let mut current = layout.eh.generated.as_deref();
    while let Some(plan) = current {
        rows.push(row(layout.outsecs[plan.section].addr.wrapping_add(plan.code_offset), plan.span));
        current = plan.next.as_deref();
    }
    Ok(rows)
}
/// Where the records of an output `.eh_frame` go.
/// `REWRITTEN`: some records may have other bytes than their input.
struct Written<'a, const REWRITTEN: bool> {
    eh: &'a EhFrames,
    frags: &'a [Frag],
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

pub fn write_eh_frame<'link>(
    par: &Par,
    cache_session: cache::CacheRecorder<'_>,
    preserve: bool,
    out: &mut ImageMut<'_>,
    files: &[FileRef<'link>],
    layout: EhLayout<'_, 'link>,
) -> Result<()> {
    let Some(FrameSections { frame: eh_sec, header: eh_hdr_sec }) = layout.sections else {
        return Ok(());
    };
    let osec = &layout.outsecs[eh_sec];
    // Without records there can still be an empty search table to write.
    if osec.is_nobits() || osec.size == 0 && eh_hdr_sec.is_none() {
        return Ok(());
    }
    if layout.eh.base.saturating_add(layout.eh.size) > osec.size {
        return Err(message(format!(
            ".eh_frame plan requires {:#x} bytes at {:#x}, but its output section has {:#x}",
            layout.eh.size, layout.eh.base, osec.size
        )));
    }
    // The records' bytes only: a script can put input sections ahead of
    // them, which the content writer fills at the same time.
    let eh_start =
        usize::try_from(osec.offset + layout.eh.base).map_err(|e| integer(e, ".eh_frame offset exceeds usize"))?;
    let eh_size = usize::try_from(layout.eh.size).map_err(|e| integer(e, ".eh_frame size exceeds usize"))?;
    let eh_end = eh_start.checked_add(eh_size).ok_or_else(|| missing(".eh_frame output range overflows usize"))?;
    out.get(eh_start..eh_end).ok_or_else(|| missing(".eh_frame output range exceeds the image"))?;
    (osec.addr + layout.eh.base)
        .checked_add(layout.eh.size)
        .ok_or_else(|| missing(".eh_frame address range overflows u64"))?;
    // Incremental recording retains each FDE's file slot for later body updates.
    let recording = cache::incremental_enabled(cache_session.read());
    let frags = &layout.eh.frags;
    let eh_out = &mut out[eh_start..eh_end];
    // Records normally occupy ascending, disjoint output ranges. That lets
    // fixed runs of records own disjoint slices of `.eh_frame`; anything
    // else keeps the single serial run over the whole section.
    // A fresh single-thread writer owns the whole zeroed section already.
    // Keep its relocation cursor and FDE allocation across fragment chunks.
    let partition = preserve || rayon::current_num_threads() > 1;
    let records = Written::<true> { eh: layout.eh, frags };
    let disjoint = partition && in_order(&records, layout.eh.size);
    let compare_runs = preserve && disjoint;
    if preserve && !disjoint {
        // Irregular plans retain the original whole-region zero + serial writer.
        eh_out.fill(0);
    }
    const RUN: usize = 4096;
    let mut runs: Vec<(&[Frag], usize, &mut [u8])> = Vec::new();
    if disjoint && frags.len() > RUN {
        let mut rest = eh_out;
        let mut base = 0usize;
        let mut first = 0;
        while first < frags.len() {
            // Offsets are at most the size of this section, which fits.
            let run = bald_eh_frame_runs::run(&records, first, RUN);
            let (start, end) = (run.start as usize, run.end as usize);
            let (gap, tail) = std::mem::take(&mut rest).split_at_mut(start - base);
            if preserve {
                clear_gap(gap);
            }
            let (bytes, tail) = tail.split_at_mut(end - start);
            runs.push((&frags[first..run.last], start, bytes));
            rest = tail;
            base = end;
            first = run.last;
        }
        if preserve {
            clear_gap(rest);
        }
    } else {
        runs.push((frags, 0, eh_out));
    }
    let context = FragContext { files, layout: &layout, osec, recording };
    let results = par
        .into_iter(runs)
        .map(|(chunk, base, run)| -> Result<WrittenRun> {
            let render = |bytes: &mut [u8]| match (layout.arch.big_endian(), compare_runs) {
                (true, true) => write_mapped::<true, true>(&context, chunk, base, bytes),
                (false, true) => write_mapped::<false, true>(&context, chunk, base, bytes),
                (true, false) => write_mapped::<true, false>(&context, chunk, base, bytes),
                (false, false) => write_mapped::<false, false>(&context, chunk, base, bytes),
            };
            if compare_runs && let Some(written) = bald_output_compare::scratch::materialize(run, render)? {
                return Ok(written);
            }
            render(run)
        })
        .collect::<Vec<_>>();
    let header = eh_hdr_sec.is_some();
    let mut fde_table = Vec::with_capacity(if header { layout.eh.fde_count } else { 0 });
    let mut fde_slots: Vec<Vec<FdeOutputSlot>> = if recording { vec![Vec::new(); files.len()] } else { Vec::new() };
    for result in results {
        let written = result?;
        if header {
            fde_table.extend(written.fdes);
        }
        for (file, slot) in written.slots {
            fde_slots[file].push(slot);
        }
    }
    if recording {
        for (i, slots) in fde_slots.into_iter().enumerate() {
            if !slots.is_empty() {
                cache::record_fde_slots(cache_session, files[i].cache_record, slots);
            }
        }
    }
    bald_plt_unwind::write(out, layout.eh, osec, layout.outsecs, &mut fde_table)?;
    // Header v1: frame pointer, count, PC/FDE pairs; wide pointers use sdata8.
    let Some(hdr_sec) = eh_hdr_sec else {
        return Ok(());
    };
    let hdr = &layout.outsecs[hdr_sec];
    if hdr.is_nobits() {
        return Ok(());
    }
    let format = if layout.eh.wide_hdr { HeaderFormat::Wide } else { HeaderFormat::Narrow };
    bald_bucket_sort::sort_by_position(par, &mut fde_table, |&(pc, _)| pc);
    if layout.eh.table == bald_eh_frame_policy::Table::Unique {
        fde_table.dedup_by_key(|entry| entry.0);
    }
    if matches!(layout.eh.table, bald_eh_frame_policy::Table::Omit | bald_eh_frame_policy::Table::Empty) {
        let width = format as usize;
        let start = usize::try_from(hdr.offset).map_err(|e| integer(e, ".eh_frame_hdr offset exceeds usize"))?;
        if layout.eh.table == bald_eh_frame_policy::Table::Empty {
            out[start + 4 + width..start + 8 + width].fill(0);
        }
        let bytes = &mut out[start..start + 4 + width];
        bytes[..4].copy_from_slice(&[1, if width == 8 { 0x1c } else { 0x1b }, 0xff, 0xff]);
        let pointer = (osec.addr + layout.eh.base).wrapping_sub(hdr.addr + 4);
        let pointer = if layout.arch.big_endian() { pointer.to_be_bytes() } else { pointer.to_le_bytes() };
        bytes[4..].copy_from_slice(if layout.arch.big_endian() { &pointer[8 - width..] } else { &pointer[..width] });
        return Ok(());
    }
    let h = usize::try_from(hdr.offset).map_err(|e| integer(e, ".eh_frame_hdr offset exceeds usize"))?;
    let header_end = clear_header_tail(out, h, fde_table.len(), layout.eh.fde_count, format)?;
    let header = out.get_mut(h..header_end).ok_or_else(|| missing(".eh_frame_hdr output range exceeds the image"))?;
    let eh_addr = osec.addr + layout.eh.base;
    let eh_pointer = eh_addr.wrapping_sub(hdr.addr.wrapping_add(4));
    let fde_count =
        u32::try_from(fde_table.len()).map_err(|e| integer(e, ".eh_frame_hdr contains more than u32::MAX FDEs"))?;
    let big = layout.arch.big_endian();
    if matches!(format, HeaderFormat::Wide) {
        header[0] = 1;
        header[1] = 0x1c; // DW_EH_PE_pcrel | sdata8
        header[2] = 0x03; // DW_EH_PE_udata4
        header[3] = 0x3c; // DW_EH_PE_datarel | sdata8
        let put = |bytes: &mut [u8], at: usize, value: u64| {
            let value = if big { value.to_be_bytes() } else { value.to_le_bytes() };
            bytes[at..at + 8].copy_from_slice(&value);
        };
        put(header, 4, eh_pointer);
        let count = if big { fde_count.to_be_bytes() } else { fde_count.to_le_bytes() };
        header[12..16].copy_from_slice(&count);
        for (entry, (pc, fde)) in header[16..].as_chunks_mut::<16>().0.iter_mut().zip(&fde_table) {
            put(entry, 0, pc.wrapping_sub(hdr.addr));
            put(entry, 8, fde.wrapping_sub(hdr.addr));
        }
        return Ok(());
    }
    let write = match (!layout.lld && layout.arch.is_32bit(), big) {
        (false, false) => bald_eh_frame_hdr::write::<false, false>,
        (false, true) => bald_eh_frame_hdr::write::<false, true>,
        (true, false) => bald_eh_frame_hdr::write::<true, false>,
        (true, true) => bald_eh_frame_hdr::write::<true, true>,
    };
    write(par, header, hdr.addr, eh_addr, &fde_table, fde_count).map_err(|far| match far {
        Far::Frames => missing(".eh_frame pointer is out of .eh_frame_hdr's signed 32-bit range"),
        // An FDE's own encoding gives its address: an object's.
        Far::Code(pc) => bald_error::message(
            bald_error_core::ErrorKind::InvalidInput,
            format!("an FDE's address {pc:#x} is too far from .eh_frame_hdr for its table"),
        )
        .into_anyhow(),
        Far::Record => missing("FDE record is out of .eh_frame_hdr's signed 32-bit range"),
    })
}

#[derive(Clone, Copy)]
enum HeaderFormat {
    Narrow = 4,
    Wide = 8,
}

// Only unused synthetic rows belong to this writer. Input sections and
// script data can occupy the rest of the output .eh_frame_hdr section.
fn clear_header_tail(
    out: &mut ImageMut<'_>,
    start: usize,
    rows: usize,
    reserved: usize,
    format: HeaderFormat,
) -> Result<usize> {
    let end = start
        .checked_add(eh_header_size(rows, format)?)
        .ok_or_else(|| missing(".eh_frame_hdr output range overflows usize"))?;
    let reserved_end = start
        .checked_add(eh_header_size(reserved, format)?)
        .ok_or_else(|| missing(".eh_frame_hdr output range overflows usize"))?;
    out.get_mut(end..reserved_end)
        .ok_or_else(|| missing(".eh_frame_hdr reserved rows exceed the image or plan"))?
        .fill(0);
    Ok(end)
}

fn eh_header_size(rows: usize, format: HeaderFormat) -> Result<usize> {
    let width = format as usize;
    rows.checked_mul(2 * width)
        .and_then(|size| size.checked_add(8 + width))
        .ok_or_else(|| missing(".eh_frame_hdr size overflows usize"))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unused_header_rows_clear_without_touching_input_payload() {
        for format in [HeaderFormat::Narrow, HeaderFormat::Wide] {
            let width = format as usize;
            let start = 16;
            let written = 8 + width + 2 * width;
            let reserved = 8 + width + 3 * 2 * width;
            let mut output = vec![0x5a; start + reserved + 64];
            let end = clear_header_tail(&mut ImageMut::new(&mut output), start, 1, 3, format).unwrap();
            assert_eq!(end, start + written);
            assert!(output[..end].iter().all(|&byte| byte == 0x5a));
            assert!(output[end..start + reserved].iter().all(|&byte| byte == 0));
            assert!(output[start + reserved..].iter().all(|&byte| byte == 0x5a));
        }
    }

    #[test]
    fn invalid_header_reservations_leave_the_output_untouched() {
        let mut output = [0x5a; 64];
        assert!(clear_header_tail(&mut ImageMut::new(&mut output), 0, 3, 1, HeaderFormat::Narrow).is_err());
        assert!(clear_header_tail(&mut ImageMut::new(&mut output), usize::MAX, 0, 0, HeaderFormat::Narrow).is_err());
        assert!(clear_header_tail(&mut ImageMut::new(&mut output), 0, 0, usize::MAX, HeaderFormat::Wide).is_err());
        assert_eq!(output, [0x5a; 64]);
    }
}
