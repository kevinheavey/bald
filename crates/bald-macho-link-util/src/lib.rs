use anyhow::{Result, anyhow, bail};
use bald_binary_read::FixedRecord;
use bald_macho_chain_encoding::Auth;
use bald_macho_core::{Def, MachoPlacements, OutSec, SegOut};
use bald_macho_ids::{AtomId, DylibOrdinal, InputSymbolId, ObjectId, OutputSegmentId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_loh::import_ord;
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::{NameId, NameTable, ObjectNames};
use bald_macho_opcodes::{Bind, Rebase, WeakBind};
use bald_macho_read::pairs::{PairedRelocation, PairedRelocations, Pairing, paired_relocations};
use bald_macho_types::{
    ARM64_RELOC_AUTHENTICATED_POINTER, ARM64_RELOC_UNSIGNED, Nlist64, RelocationInfo, S_THREAD_LOCAL_VARIABLES,
};
use rayon::prelude::*;

#[inline(always)]
fn relocation_field(bytes: &[u8], offset: usize) -> Result<FixedRecord<'_, 8>> {
    // Sections an object lays over one another (a damaged one) can leave a
    // pointer field past the bytes its section has.
    FixedRecord::at(bytes, offset).ok_or_else(|| {
        bald_error::message(
            bald_error_core::ErrorKind::InvalidInput,
            "a Mach-O relocation's pointer field is outside its section's bytes",
        )
        .into_anyhow()
    })
}

/// The data segment holding `address`, and that segment.
fn data_segment(
    data_segments: &[SegOut],
    text_segment_index: OutputSegmentId,
    address: u64,
) -> Option<(OutputSegmentId, &SegOut)> {
    let (k, segment) =
        (data_segments.iter().enumerate()).find(|(_, sg)| address >= sg.vmaddr && address < sg.vmaddr + sg.vmsize)?;
    Some((OutputSegmentId::from_usize_unchecked(text_segment_index.index() + 1 + k), segment))
}

/// Where placed section `si` of object `oi` lands, when dyld fixes up
/// pointers in it at all. Zero-fill holds none. Debug data is not slid at
/// runtime: a debugger applies the slide itself, and ld64 emits no fixups
/// for it. Fixing it up would also corrupt chained fixups, whose `next`
/// counts 4-byte strides that DWARF's unaligned address fields cannot meet.
#[inline]
fn fixup_section_addr(out_sections: &[OutSec], placements: &MachoPlacements, oi: usize, si: usize) -> Option<u64> {
    let pl = placements.get(AtomId::from_indices_unchecked(oi, si))?;
    let out = &out_sections[pl.out_sec.index()];
    if out.zerofill
        || (out.in_segment(bald_macho_types::Segment::Dwarf) || out.in_segment(bald_macho_types::Segment::Llvm))
    {
        return None;
    }
    Some(out.addr + pl.offset)
}

/// An 8-byte data pointer. An authenticated pointer is one too; what differs
/// is that dyld signs it.
#[inline]
fn is_data_pointer(obj: &MachoObject<'_>, r: &RelocationInfo) -> bool {
    if obj.cputype == bald_macho_types::CPU_TYPE_ARM {
        r.r_type() == bald_macho_types::ARM_RELOC_VANILLA && !r.pcrel() && r.field_width() == 4
    } else {
        matches!(r.r_type(), ARM64_RELOC_UNSIGNED | ARM64_RELOC_AUTHENTICATED_POINTER) && r.field_width() == 8
    }
}

/// A movw/movt pair (`ARM_RELOC_HALF`) holds an absolute address that no
/// rebase or bind can patch, so a slidable image may only use it for an
/// absolute value. ld64 refuses the rest.
#[cold]
fn half_needs_fixup(input: &PointerInputs<'_>, oi: usize, r: &RelocationInfo, sec: &MachoSection) -> Result<()> {
    let obj = &input.objects[oi];
    let target = if r.is_extern() {
        let symbol_id = SymbolId::from_raw(r.symbolnum());
        let symbol = &obj.symbols[symbol_id.index()];
        let name = input.object_names.get(InputSymbolId::new(ObjectId::from_usize_unchecked(oi), symbol_id));
        if symbol.is_absolute()
            || (!symbol.is_defined_sect() && matches!(input.globals.get(&name), Some(Def::Absolute { .. })))
        {
            return Ok(());
        }
        let imported = import_ord(obj, *r, name, input.imports).is_some();
        let kind = if imported { "an imported symbol" } else { "a symbol in the image" };
        format!("{kind} `{}`", String::from_utf8_lossy(obj.sym_name(symbol)))
    } else if r.symbolnum() == 0 {
        // Section 0 marks an absolute value (a scattered one sets a high bit).
        return Ok(());
    } else {
        "an address in the image".to_owned()
    };
    bail!(
        "{}: movw/movt in {},{} at offset {:#x} takes the absolute address of {target}, which no \
         dyld fixup can slide; compile without -mdynamic-no-pic or link with -no_pie",
        obj.name,
        sec.segname,
        sec.sectname,
        r.r_address
    )
}

fn pointer_addend(obj: &MachoObject<'_>, sec: &MachoSection, r: &RelocationInfo) -> Result<i64> {
    let bytes = obj.section_bytes(sec);
    let offset = r.r_address as usize;
    if r.field_width() == 4 {
        return Ok(i64::from(i32::from_le_bytes(bytes[offset..offset + 4].try_into()?)));
    }
    Ok(relocation_field(bytes, offset)?.i64_le::<0>())
}

/// An authenticated pointer's signing scheme and addend, lifted from the
/// INPUT's field: relocation has already replaced the output slot with the
/// resolved address.
#[inline]
fn auth_and_addend(obj: &MachoObject<'_>, sec: &MachoSection, r: &RelocationInfo) -> Result<Option<(Auth, i64)>> {
    if r.r_type() != ARM64_RELOC_AUTHENTICATED_POINTER {
        return Ok(None);
    }
    let field = relocation_field(obj.section_bytes(sec), r.r_address as usize)?.u64_le::<0>();
    Ok(Some(bald_macho_chain_encoding::decode_auth(field)))
}

/// Inputs used to find pointers that dyld must fix up.
pub struct PointerInputs<'a> {
    pub names: &'a NameTable<'a>,
    pub weak_imports: &'a NameSet,
    pub out_sections: &'a [OutSec],
    pub placements: &'a MachoPlacements,
    pub objects: &'a [MachoObject<'a>],
    /// Resolved definitions: a pointer to an absolute one is not slid.
    pub globals: &'a NameMap<Def>,
    pub object_names: &'a ObjectNames,
    pub imports: &'a NameMap<DylibOrdinal>,
    pub text_segment_index: OutputSegmentId,
    pub data_segments: &'a [SegOut],
    pub image_base: u64,
    pub text_vmsize: u64,
    /// Weak definitions of this image that dyld coalesces: their pointers
    /// need weak binds, plus rebases when encoded as classic fixups.
    pub weak_defs: &'a NameSet,
    /// `-no_pie`: the image loads where it was linked, so a pointer into it
    /// needs no rebase, wherever it is; binds and weak binds still apply.
    pub no_pie: bool,
}

/// The pointers dyld fixes up at load time.
#[derive(Default)]
pub struct DataPointers {
    pub direct_binds: Vec<NamedBind>,
    pub rebases: Vec<Rebase>,
    pub weak_binds: Vec<WeakBind>,
}

pub fn collect_pointers(par: &bald_par::Par, input: &PointerInputs<'_>) -> Result<DataPointers> {
    // Each object's entries depend on it alone; keep object order.
    let per_object: Vec<DataPointers> =
        par.iter(input.objects).enumerate().map(|(oi, _)| object_pointers(input, oi)).collect::<Result<_>>()?;
    let mut pointers = DataPointers::default();
    for object in per_object {
        pointers.direct_binds.extend(object.direct_binds);
        pointers.rebases.extend(object.rebases);
        pointers.weak_binds.extend(object.weak_binds);
    }
    Ok(pointers)
}

/// What a pointer to a relocation's target needs from dyld.
#[derive(Clone, Copy)]
pub enum Need {
    /// Nothing: an absolute value does not move with the image.
    Constant,
    /// The address of another image's definition.
    Import(NameId, DylibOrdinal),
    /// This image's weak definition, unless dyld takes another image's.
    Shared,
    /// An address in this image, which slides with it.
    Own,
}

#[inline(always)]
fn need(input: &PointerInputs<'_>, object: usize, r: RelocationInfo) -> Need {
    if !r.is_extern() {
        return Need::Own;
    }
    let index = SymbolId::from_raw(r.symbolnum());
    let symbol = &input.objects[object].symbols[index.index()];
    let name = input.object_names.get(InputSymbolId::new(ObjectId::from_usize_unchecked(object), index));
    let own = symbol.is_defined_sect();
    if symbol.is_absolute()
        || ((!own || (symbol.is_weak_def() && symbol.is_ext()))
            && matches!(input.globals.get(&name), Some(Def::Absolute { .. })))
    {
        return Need::Constant;
    }
    if !own && let Some(&ordinal) = input.imports.get(&name) {
        return Need::Import(name, ordinal);
    }
    // A local symbol is its own object's, whatever a global of the same name
    // coalesces to.
    if symbol.is_ext() && input.weak_defs.contains(&name) {
        return Need::Shared;
    }
    Need::Own
}

fn object_pointers(input: &PointerInputs<'_>, oi: usize) -> Result<DataPointers> {
    let mut pointers = DataPointers::default();
    for si in 0..input.objects[oi].sections.len() {
        section_pointers(input, oi, si, &mut pointers)?;
    }
    Ok(pointers)
}

/// The start of a section that may have pointers, and its relocations.
#[inline(always)]
fn pointer_section<'a>(input: &PointerInputs<'a>, oi: usize, si: usize) -> Option<(u64, PairedRelocations<'a>)> {
    let obj = &input.objects[oi];
    let sec = &obj.sections[si];
    if sec.relocs.is_empty() || !obj.references.has_pointers(sec.input_section.index()) {
        return None;
    }
    let start = fixup_section_addr(input.out_sections, input.placements, oi, si)?;
    Some((start, paired_relocations(&sec.relocs, obj.cputype)))
}

/// Add the pointers of a section.
fn section_pointers(input: &PointerInputs<'_>, oi: usize, si: usize, pointers: &mut DataPointers) -> Result<()> {
    let Some((start, relocs)) = pointer_section(input, oi, si) else { return Ok(()) };
    // Most sections have no pointer relocation, so ownership is checked only
    // once one is found.
    let mut owned = false;
    for paired in relocs {
        if !is_pointer(input, oi, si, &paired)? {
            continue;
        }
        if !owned && !owns_fixups(input.out_sections, input.placements, oi, si) {
            return Ok(());
        }
        owned = true;
        add_pointer(input, oi, si, start, &paired, pointers)?;
    }
    Ok(())
}

/// A thread-local descriptor holds { thunk, key, offset }: the thunk is
/// BOUND (to __tlv_bootstrap) and the offset is rewritten to a
/// region-relative value after relocation — neither is a pointer dyld
/// should slide, so nothing in this section is rebased.
#[inline(always)]
fn holds_descriptors(sec: &MachoSection) -> bool {
    sec.sect_type() == S_THREAD_LOCAL_VARIABLES
}

/// A pointer of 4 bytes, which dyld cannot fix up on a 64-bit machine.
#[inline(always)]
fn is_narrow(obj: &MachoObject<'_>, sec: &MachoSection, r: &RelocationInfo) -> bool {
    !holds_descriptors(sec)
        && obj.cputype != bald_macho_types::CPU_TYPE_ARM
        && r.r_type() == ARM64_RELOC_UNSIGNED
        && !r.pcrel()
        && r.field_width() == 4
}

/// Whether a relocation makes a pointer. The UNSIGNED half of a SUBTRACTOR
/// pair stores a difference, which no slide changes.
#[inline(always)]
fn is_pointer(input: &PointerInputs<'_>, oi: usize, si: usize, paired: &PairedRelocation) -> Result<bool> {
    if paired.pairing == Pairing::Minuend {
        return Ok(false);
    }
    let obj = &input.objects[oi];
    let sec = &obj.sections[si];
    let r = paired.reloc;
    if obj.cputype == bald_macho_types::CPU_TYPE_ARM
        && r.r_type() == bald_macho_types::ARM_RELOC_HALF
        && !input.no_pie
        && !holds_descriptors(sec)
    {
        half_needs_fixup(input, oi, &r, sec)?;
        return Ok(false);
    }
    Ok(is_data_pointer(obj, &r) || is_narrow(obj, sec, &r))
}

/// Where dyld finds the field of a pointer, if it is in a data segment. dyld
/// fixes up 8-byte pointers in writable segments only. ld64 rejects anything
/// else, as text or 32-bit relocations.
#[inline(always)]
fn field_spot(
    input: &PointerInputs<'_>,
    obj: &MachoObject<'_>,
    sec: &MachoSection,
    address: u64,
    need: Need,
    narrow: bool,
) -> Result<Option<(OutputSegmentId, u64)>> {
    if narrow || address < input.image_base + input.text_vmsize {
        return Err(unfixable(obj, sec, address, need, narrow));
    }
    let Some((seg, segment)) = data_segment(input.data_segments, input.text_segment_index, address) else {
        return Ok(None);
    };
    // dyld makes only SG_READ_ONLY segments writable while it applies
    // fixups; `-segprot` may map another read-only.
    if segment.initprot & bald_macho_types::VM_PROT_WRITE == 0 && segment.flags & bald_macho_types::SG_READ_ONLY == 0 {
        return Err(unwritable(obj, sec, address, need, segment));
    }
    Ok(Some((seg, address - segment.vmaddr)))
}

/// Whether a pointer stays as it was written: a value that doesn't move, or
/// a field that dyld does not slide.
#[inline(always)]
fn stays(input: &PointerInputs<'_>, sec: &MachoSection, need: Need) -> bool {
    match need {
        Need::Constant => true,
        Need::Shared => holds_descriptors(sec),
        Need::Own => input.no_pie || holds_descriptors(sec),
        Need::Import(..) => false,
    }
}

/// The addend that dyld is told. It overwrites the field, so a bind carries
/// the field's own addend, besides one that a record before this states.
#[inline(always)]
fn bind_addend(
    obj: &MachoObject<'_>,
    sec: &MachoSection,
    paired: &PairedRelocation,
    signing: Option<(Auth, i64)>,
) -> Result<i64> {
    let stored = match signing {
        Some((_, addend)) => addend,
        None => pointer_addend(obj, sec, &paired.reloc)?,
    };
    Ok(stored.wrapping_add(paired.addend()))
}

/// Add what dyld has to do for one pointer.
#[inline(always)]
fn add_pointer(
    input: &PointerInputs<'_>,
    oi: usize,
    si: usize,
    start: u64,
    paired: &PairedRelocation,
    pointers: &mut DataPointers,
) -> Result<()> {
    let obj = &input.objects[oi];
    let sec = &obj.sections[si];
    let r = paired.reloc;
    let signing = auth_and_addend(obj, sec, &r)?;
    let need = need(input, oi, r);
    if stays(input, sec, need) {
        // Only dyld can sign a pointer, and it has no fixup for a constant.
        return if signing.is_some() && matches!(need, Need::Constant) {
            Err(signed_constant(obj, sec, &r))
        } else {
            Ok(())
        };
    }
    let address = start + r.r_address as u64;
    let Some((seg, seg_off)) = field_spot(input, obj, sec, address, need, is_narrow(obj, sec, &r))? else {
        return Ok(());
    };
    let auth = signing.map(|(auth, _)| auth);
    match need {
        Need::Constant => {}
        Need::Own => pointers.rebases.push(Rebase { seg, seg_off, auth }),
        Need::Import(name, dylib_ordinal) => {
            let addend = bind_addend(obj, sec, paired, signing)?;
            pointers.direct_binds.push(NamedBind {
                name,
                bind: Bind {
                    seg,
                    seg_off,
                    dylib_ordinal,
                    // Use the canonical target of N_INDR and -alias imports.
                    name: input.names[name].to_vec(),
                    addend,
                    weak: input.weak_imports.contains(&name),
                    auth,
                },
            });
        }
        Need::Shared => {
            // Record the input addend; the relocated field holds the linked
            // definition plus that addend.
            let addend = bind_addend(obj, sec, paired, signing)?;
            let symbol = &obj.symbols[SymbolId::from_raw(r.symbolnum()).index()];
            pointers.weak_binds.push(WeakBind {
                seg,
                seg_off,
                name: obj.sym_name(symbol).to_vec(),
                addend: without_thumb(obj, symbol, addend, auth.is_some()),
                auth,
            });
        }
    }
    Ok(())
}

/// The field of a pointer to a Thumb definition in this object carries the
/// Thumb bit, which the bound address already holds (ld64 drops it).
#[inline(always)]
fn without_thumb(obj: &MachoObject<'_>, symbol: &Nlist64, stored: i64, signed: bool) -> i64 {
    let thumb = obj.cputype == bald_macho_types::CPU_TYPE_ARM
        && symbol.is_defined_sect()
        && symbol.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0;
    if thumb && !signed { stored & !1 } else { stored }
}

#[cold]
fn signed_constant(obj: &MachoObject<'_>, sec: &MachoSection, r: &RelocationInfo) -> anyhow::Error {
    let symbol = &obj.symbols[r.symbolnum() as usize];
    anyhow!(
        "{}: authenticated pointer in {},{} at offset {:#x} takes the absolute symbol `{}`, which dyld cannot sign",
        obj.name,
        sec.segname,
        sec.sectname,
        r.r_address,
        String::from_utf8_lossy(obj.sym_name(symbol))
    )
}

impl Need {
    fn fixup(self) -> &'static str {
        if matches!(self, Self::Import(..)) { "bind" } else { "rebase" }
    }
}

/// A pointer of 4 bytes, or one among the code. armv7 too: dyld slides text
/// only for i386, and the signed text pages cannot be written. ld64 turns PIE
/// off instead, or refuses a dylib; as for movw/movt, `-no_pie` links it.
#[cold]
fn unfixable(obj: &MachoObject<'_>, sec: &MachoSection, address: u64, need: Need, narrow: bool) -> anyhow::Error {
    let fixup = need.fixup();
    if narrow {
        return anyhow!(
            "{}: 32-bit pointer at {address:#x} in {},{} needs a {fixup}, which dyld cannot apply to 4 bytes",
            obj.name,
            sec.segname,
            sec.sectname
        );
    }
    anyhow!(
        "{}: pointer at {address:#x} in read-only {},{} needs a {fixup} (a text relocation)",
        obj.name,
        sec.segname,
        sec.sectname
    )
}

#[cold]
fn unwritable(obj: &MachoObject<'_>, sec: &MachoSection, address: u64, need: Need, segment: &SegOut) -> anyhow::Error {
    anyhow!(
        "{}: pointer at {address:#x} in {},{} needs a {}, but segment {} is not writable",
        obj.name,
        sec.segname,
        sec.sectname,
        need.fixup(),
        segment.name
    )
}

/// A direct dyld bind together with the interned identity of its symbol.
/// Keeping the ID beside the byte-level bind avoids recovering identity from
/// the serialized name in the finish phase.
pub struct NamedBind {
    pub name: NameId,
    pub bind: Bind,
}

// Coalesced atoms share output bytes; only the recorded output part owns
// their runtime fixups.
#[inline]
fn owns_fixups(output: &[OutSec], placements: &MachoPlacements, oi: usize, si: usize) -> bool {
    let atom = AtomId::from_indices_unchecked(oi, si);
    let Some(placement) = placements.get(atom) else {
        return false;
    };
    let parts = &output[placement.out_sec.index()].parts;
    let first = parts.partition_point(|(_, offset)| *offset < placement.offset);
    parts[first..].iter().take_while(|(_, offset)| *offset == placement.offset).any(|(owner, _)| *owner == atom)
}
