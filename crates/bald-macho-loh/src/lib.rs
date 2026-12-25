use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_name_map::NameMap;
use rustc_hash::FxHashSet;

use bald_macho_core::{MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, DylibOrdinal, InputSectionId, ObjectId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_names::NameId;
use bald_macho_types::{
    FieldWidth, LOH_ARM64_ADRP_ADD, LOH_ARM64_ADRP_ADD_LDR, LOH_ARM64_ADRP_ADD_STR, LOH_ARM64_ADRP_ADRP,
    LOH_ARM64_ADRP_LDR, LOH_ARM64_ADRP_LDR_GOT, LOH_ARM64_ADRP_LDR_GOT_LDR, LOH_ARM64_ADRP_LDR_GOT_STR, RelocationInfo,
};
use bald_output_field::{Field, LeField};
use bald_parallel_write::image::ImageMut;

pub fn relocation_field<'a>(
    out: &'a mut [u8],
    offset: usize,
    width: FieldWidth,
    object_name: &str,
) -> Result<LeField<'a>> {
    let width = width.bytes();
    LeField::at(out, offset, width).with_context(|| {
        format!("{object_name}: relocation field at {offset:#x} (+{width} bytes) is outside the output")
    })
}

pub fn relocation_field32<'a>(out: &'a mut [u8], offset: usize, object_name: &str) -> Result<Field<'a, 4>> {
    let output_len = out.len();
    Field::at(out, offset).with_context(|| {
        format!("{object_name}: relocation field at {offset:#x} (+4 bytes) is outside the {output_len:#x}-byte output")
    })
}

/// An instruction a hint names, by its place in the output and its address.
#[derive(Clone, Copy)]
struct HintLocation {
    field: usize,
    pc: u64,
}

/// The dylib ordinal for an extern relocation targeting an import, if any.
pub fn import_ord(
    obj: &MachoObject,
    r: RelocationInfo,
    name: NameId,
    imports: &NameMap<DylibOrdinal>,
) -> Option<DylibOrdinal> {
    if !r.is_extern() {
        return None;
    }
    let symbol_id = SymbolId::from_raw(r.symbolnum());
    let sym = &obj.symbols[symbol_id.index()];
    if sym.is_defined_sect() || sym.is_absolute() {
        return None;
    }
    imports.get(&name).copied()
}

/// An object's code sections as `(start, end, index)`, by start address.
/// Code sections never overlap, and dead stripping splits an object into a
/// section per function, so hints find theirs by binary search.
fn code_ranges(object: &MachoObject) -> Vec<(u64, u64, usize)> {
    let mut ranges: Vec<_> = (object.sections.iter().enumerate())
        .filter(|(_, sec)| sec.is_code())
        .filter_map(|(si, sec)| Some((sec.addr, sec.addr.checked_add(sec.size)?, si)))
        .collect();
    ranges.sort_unstable();
    ranges
}

/// A code section, and where the output holds it.
#[derive(Clone, Copy)]
struct Placed {
    /// Its input addresses.
    start: u64,
    end: u64,
    /// The first address that may belong to a later section.
    next: u64,
    section: InputSectionId,
    /// Its place in the output and its address; none if it has no bytes there.
    output: Option<(u64, u64)>,
}

impl Placed {
    /// The last section that starts at or before `address`.
    fn find(inputs: &HintInputs, code: &[(u64, u64, usize)], oi: ObjectId, address: u64) -> Option<Self> {
        let after = code.partition_point(|&(start, _, _)| start <= address);
        let &(start, end, si) = code.get(after.checked_sub(1)?)?;
        let section = InputSectionId::from_usize_unchecked(si);
        let output = || {
            let placement = inputs.placements.get(AtomId::new(oi, section))?;
            let output = inputs.out_secs.get(placement.out_sec.index()).filter(|output| !output.zerofill)?;
            Some((u64::from(output.offset).checked_add(placement.offset)?, output.addr.checked_add(placement.offset)?))
        };
        let next = code.get(after).map_or(u64::MAX, |&(start, _, _)| start);
        Some(Self { start, end, next, section, output: output() })
    }

    /// Where the instruction at `address` is, if this section holds it.
    fn locate(&self, out_len: usize, address: u64) -> Option<HintLocation> {
        if address & 3 != 0 || address < self.start || address.checked_add(4)? > self.end {
            return None;
        }
        let ((field, pc), offset) = (self.output?, address - self.start);
        let field = usize::try_from(field.checked_add(offset)?).ok()?;
        if field.checked_add(4)? > out_len {
            return None;
        }
        Some(HintLocation { field, pc: pc.checked_add(offset)? })
    }
}

/// The section [`Placed::find`] gives for `address`. Hints come function by
/// function, so it is mostly the last hint's.
fn placed(
    last: &mut Option<Placed>,
    inputs: &HintInputs,
    code: &[(u64, u64, usize)],
    oi: ObjectId,
    address: u64,
) -> Option<Placed> {
    if last.is_none_or(|last| address < last.start || address >= last.next) {
        *last = Placed::find(inputs, code, oi, address);
    }
    *last
}

fn adrp_page(instruction: u32, pc: u64) -> Option<u64> {
    if instruction & 0x9f00_0000 != 0x9000_0000 {
        return None;
    }
    let pages = bald_aarch64_encoding::adr_immediate(instruction);
    Some(((pc & !0xfff) as i64).wrapping_add(pages << 12) as u64)
}

fn encode_adr(pc: u64, target: u64, register: u32) -> Option<u32> {
    if register == 31 {
        return None;
    }
    let displacement = i128::from(target) - i128::from(pc);
    if !(-(1i128 << 20)..(1i128 << 20)).contains(&displacement) {
        return None;
    }
    Some(bald_aarch64_encoding::patch_adr(0x1000_0000 | register, displacement as i64))
}

fn encode_adrp_add(pc: u64, target: u64, register: u32) -> Option<(u32, u32)> {
    if register == 31 {
        return None;
    }
    let pages = (i128::from(target & !0xfff) - i128::from(pc & !0xfff)) >> 12;
    if !(-(1i128 << 20)..(1i128 << 20)).contains(&pages) {
        return None;
    }
    let adrp = bald_aarch64_encoding::patch_adr(0x9000_0000 | register, pages as i64);
    let add = 0x9100_0000 | (((target as u32) & 0xfff) << 10) | (register << 5) | register;
    Some((adrp, add))
}

fn got_location(out_len: usize, out_secs: &[OutSec], address: u64) -> Option<(usize, &OutSec)> {
    let address_end = address.checked_add(8)?;
    let section = out_secs.iter().find(|section| {
        !section.zerofill
            && address >= section.addr
            && section
                .addr
                .checked_add(section.extent.allocated())
                .is_some_and(|section_end| address_end <= section_end)
    })?;
    let field = u64::from(section.offset).checked_add(address - section.addr)?;
    let field = usize::try_from(field).ok()?;
    if field.checked_add(8)? > out_len {
        return None;
    }
    Some((field, section))
}

fn adrp_add_target(adrp: u32, adrp_pc: u64, add: u32) -> Option<(u32, u64)> {
    if add & 0xffc0_0000 != 0x9100_0000 {
        return None;
    }
    let register = adrp & 31;
    if register == 31 || (add >> 5) & 31 != register || add & 31 != register {
        return None;
    }
    let target = adrp_page(adrp, adrp_pc)?.checked_add(((add >> 10) & 0xfff) as u64)?;
    Some((register, target))
}

fn word(out: &ImageMut<'_>, at: usize) -> u32 {
    Le::get_at(&out[at..at + 4], 0)
}

fn relax_adrp_add(out: &mut ImageMut<'_>, adrp_field: usize, adrp_pc: u64, add_field: usize) -> bool {
    let adrp = word(out, adrp_field);
    let add = word(out, add_field);
    let Some((register, target)) = adrp_add_target(adrp, adrp_pc, add) else {
        return false;
    };
    let Some(adr) = encode_adr(adrp_pc, target, register) else {
        return false;
    };
    Le::put_at::<u32>(out, adrp_field, adr);
    Le::put_at::<u32>(out, add_field, 0xd503_201f);
    true
}

fn relax_adrp_adrp(
    out: &mut ImageMut<'_>,
    first_field: usize,
    first_pc: u64,
    second_field: usize,
    second_pc: u64,
) -> bool {
    if second_field <= first_field {
        return false;
    }
    let first = word(out, first_field);
    let second = word(out, second_field);
    if first & 31 == 31 || first & 31 != second & 31 {
        return false;
    }
    let (Some(first_page), Some(second_page)) = (adrp_page(first, first_pc), adrp_page(second, second_pc)) else {
        return false;
    };
    if first_page != second_page {
        return false;
    }
    Le::put_at::<u32>(out, second_field, 0xd503_201f);
    true
}

fn literal_load(instruction: u32, pc: u64, target: u64) -> Option<u32> {
    let (scale, literal_opcode) = match instruction & 0xffc0_0000 {
        0xb940_0000 => (2, 0x1800_0000),
        0xf940_0000 => (3, 0x5800_0000),
        0xb980_0000 => (2, 0x9800_0000),
        _ => return None,
    };
    let effective_target = target.checked_add((((instruction >> 10) & 0xfff) as u64).checked_shl(scale)?)?;
    let displacement = i128::from(effective_target) - i128::from(pc);
    if displacement & 3 != 0 || !(-(1i128 << 20)..(1i128 << 20)).contains(&displacement) {
        return None;
    }
    let immediate = ((displacement >> 2) as u32) & 0x7ffff;
    Some(literal_opcode | (immediate << 5) | (instruction & 31))
}

fn fold_pageoff_into_memory(instruction: u32, target: u64, is_load: bool) -> Option<u32> {
    let (scale, instruction_is_load) = match instruction & 0xffc0_0000 {
        0x3900_0000 => (0, false),
        0x3940_0000 | 0x3980_0000 | 0x39c0_0000 => (0, true),
        0x7900_0000 => (1, false),
        0x7940_0000 | 0x7980_0000 | 0x79c0_0000 => (1, true),
        0xb900_0000 => (2, false),
        0xb940_0000 | 0xb980_0000 => (2, true),
        0xf900_0000 => (3, false),
        0xf940_0000 => (3, true),
        0x3d00_0000 => (0, false),
        0x3d40_0000 => (0, true),
        0x7d00_0000 => (1, false),
        0x7d40_0000 => (1, true),
        0xbd00_0000 => (2, false),
        0xbd40_0000 => (2, true),
        0xfd00_0000 => (3, false),
        0xfd40_0000 => (3, true),
        0x3d80_0000 => (4, false),
        0x3dc0_0000 => (4, true),
        _ => return None,
    };
    if instruction_is_load != is_load {
        return None;
    }
    // Removing a nonzero ADD changes Xn's value. An integer store that also
    // reads Xn/Wn as data must keep it; SIMD registers have a separate bank.
    if !is_load && target & 0xfff != 0 && instruction & (1 << 26) == 0 && instruction & 31 == (instruction >> 5) & 31 {
        return None;
    }
    let existing = u64::from((instruction >> 10) & 0xfff) << scale;
    let offset = (target & 0xfff).checked_add(existing)?;
    let alignment = 1u64 << scale;
    if offset & (alignment - 1) != 0 || offset / alignment > 0xfff {
        return None;
    }
    Some((instruction & !(0xfff << 10)) | ((offset as u32 >> scale) << 10))
}

fn relax_adrp_ldr(out: &mut ImageMut<'_>, adrp_field: usize, adrp_pc: u64, load_field: usize, load_pc: u64) -> bool {
    let adrp = word(out, adrp_field);
    let load = word(out, load_field);
    if adrp & 31 == 31 || (load >> 5) & 31 != adrp & 31 {
        return false;
    }
    let Some(page) = adrp_page(adrp, adrp_pc) else {
        return false;
    };
    let Some(literal) = literal_load(load, load_pc, page) else {
        return false;
    };
    Le::put_at::<u32>(out, adrp_field, 0xd503_201f);
    Le::put_at::<u32>(out, load_field, literal);
    true
}

fn relax_adrp_add_memory(
    out: &mut ImageMut<'_>,
    adrp_field: usize,
    adrp_pc: u64,
    add_field: usize,
    memory_field: usize,
    memory_pc: u64,
    is_load: bool,
) -> bool {
    let adrp = word(out, adrp_field);
    let add = word(out, add_field);
    let Some((target_register, target)) = adrp_add_target(adrp, adrp_pc, add) else {
        return false;
    };
    let memory = word(out, memory_field);
    if (memory >> 5) & 31 != target_register {
        return false;
    }
    if is_load && let Some(literal) = literal_load(memory, memory_pc, target) {
        Le::put_at::<u32>(out, adrp_field, 0xd503_201f);
        Le::put_at::<u32>(out, add_field, 0xd503_201f);
        Le::put_at::<u32>(out, memory_field, literal);
        return true;
    }
    let Some(folded) = fold_pageoff_into_memory(memory, target, is_load) else {
        return false;
    };
    Le::put_at::<u32>(out, add_field, 0xd503_201f);
    Le::put_at::<u32>(out, memory_field, folded);
    true
}

fn got_target(
    out: &ImageMut<'_>,
    out_secs: &[OutSec],
    rebased_slots: &FxHashSet<u64>,
    adrp: u32,
    adrp_pc: u64,
    load: u32,
) -> Option<(u32, u64)> {
    if load & 0xffc0_0000 != 0xf940_0000 {
        return None;
    }
    let adrp_register = adrp & 31;
    let target_register = load & 31;
    if adrp_register == 31 || target_register != adrp_register || (load >> 5) & 31 != adrp_register {
        return None;
    }
    let got_address = adrp_page(adrp, adrp_pc)?.checked_add((((load >> 10) & 0xfff) as u64) << 3)?;
    // Only a slot dyld merely slides holds the load's result: an absolute
    // value stays put while the code moves, and dyld re-points a bound or
    // weak-bound slot at whichever definition wins.
    if !rebased_slots.contains(&got_address) {
        return None;
    }
    let (got_field, section) = got_location(out.len(), out_secs, got_address)?;
    if !section.is_section(bald_macho_types::SectionKind::Got) {
        return None;
    }
    let target = Le::get_at::<u64>(&out[got_field..got_field + 8], 0);
    (target != 0).then_some((target_register, target))
}

fn relax_adrp_ldr_got(
    out: &mut ImageMut<'_>,
    out_secs: &[OutSec],
    rebased_slots: &FxHashSet<u64>,
    adrp_field: usize,
    adrp_pc: u64,
    got_load_field: usize,
    tail: Option<GotTail>,
) -> bool {
    let adrp = word(out, adrp_field);
    let got_load = word(out, got_load_field);
    // A load already relaxed to `add` (no slot) names its target directly.
    let found = match adrp_add_target(adrp, adrp_pc, got_load) {
        Some(direct) => Some(direct),
        None => got_target(out, out_secs, rebased_slots, adrp, adrp_pc, got_load),
    };
    let Some((target_register, target)) = found else {
        return false;
    };

    if let Some(tail) = tail {
        let tail_instruction = word(out, tail.field);
        if tail_instruction & 0x3a00_0000 != 0x3800_0000 || (tail_instruction >> 5) & 31 != target_register {
            return false;
        }
        if tail.is_load
            && let Some(literal) = literal_load(tail_instruction, tail.pc, target)
        {
            Le::put_at::<u32>(out, adrp_field, 0xd503_201f);
            Le::put_at::<u32>(out, got_load_field, 0xd503_201f);
            Le::put_at::<u32>(out, tail.field, literal);
            return true;
        }
    }

    if let Some(adr) = encode_adr(adrp_pc, target, target_register) {
        Le::put_at::<u32>(out, adrp_field, adr);
        Le::put_at::<u32>(out, got_load_field, 0xd503_201f);
    } else if let Some((adrp, add)) = encode_adrp_add(adrp_pc, target, target_register) {
        Le::put_at::<u32>(out, adrp_field, adrp);
        Le::put_at::<u32>(out, got_load_field, add);
    } else {
        return false;
    }
    true
}

#[repr(C)]
#[derive(Clone, Copy)]
struct GotTail {
    field: usize,
    pc: u64,
    is_load: bool,
}

/// Apply every object's safe ARM64 linker optimization hints, after
/// ordinary relocations, with the result of applying them one object after
/// another. A hint rewrites instructions of one code atom, reading only
/// those and the finished GOT, so a hint whose atom shares no output bytes
/// can apply beside other objects' hints. A folded code atom is placed at
/// its representative, where other objects' hints also write: hints in a
/// `shared` atom (a folded atom or a representative) apply afterwards, in
/// input order. Only GOT loads through `rebased_slots`, the slots holding
/// an image address dyld merely slides, are relaxed.
///
/// Only hints in atoms that the output holds from an offset in
/// `inputs.within` on
/// are applied.
///
/// # Safety
/// Nothing else may access those atoms, or write the GOT, meanwhile.
pub unsafe fn apply_optimization_hints_arm64(
    par: &bald_par::Par,
    view: bald_parallel_write::SharedMut<'_, u8>,
    inputs: &HintInputs<'_>,
    objects: &[MachoObject],
    shared: &FxHashSet<AtomId>,
) -> usize {
    use rayon::prelude::*;
    let (applied, deferred): (Vec<usize>, Vec<Option<Deferred>>) = par
        .iter(objects)
        .enumerate()
        .map(|(oi, object)| {
            // SAFETY: each object's hints here access only instructions
            // inside its own placed code atoms that share no bytes, and
            // GOT slots, which no hint writes.
            let mut out = unsafe { ImageMut::from_shared(view) };
            apply_object(&mut out, inputs, ObjectId::from_usize_unchecked(oi), object, shared)
        })
        .unzip();
    let mut applied = applied.into_iter().sum();
    // SAFETY: as above, now with no other hint being applied.
    let out = &mut unsafe { ImageMut::from_shared(view) };
    for (oi, deferred) in deferred.into_iter().enumerate() {
        let Some(Deferred { code, hints }) = deferred else { continue };
        let (oi, object) = (ObjectId::from_usize_unchecked(oi), &objects[oi]);
        let mut last = None;
        for index in hints {
            let hint = &object.optimization_hints[index];
            if let Some(section) = placed(&mut last, inputs, &code, oi, hint.args[0]) {
                applied += usize::from(apply_hint(out, inputs, (hint.kind, hint.args), &section));
            }
        }
    }
    applied
}

/// What every hint reads besides its own instructions.
pub struct HintInputs<'a> {
    pub out_secs: &'a [OutSec],
    pub placements: &'a MachoPlacements,
    pub rebased_slots: &'a FxHashSet<u64>,
    /// Where in the output the atoms whose hints apply start.
    pub within: std::ops::Range<u64>,
}

/// An object's hints in shared atoms, by index, in the order to apply them.
struct Deferred {
    code: Vec<(u64, u64, usize)>,
    hints: Vec<usize>,
}

/// Whether the output holds some code of `object` in `inputs.within`.
fn any_within(inputs: &HintInputs, oi: ObjectId, object: &MachoObject) -> bool {
    let places = inputs.placements.entries.get(oi.index()).unwrap_or_default();
    object.sections.iter().zip(places).any(|(section, place)| {
        section.is_code()
            && place.is_some_and(|place| {
                let output = &inputs.out_secs[place.out_sec.index()];
                inputs.within.contains(&(u64::from(output.offset) + place.offset))
            })
    })
}

/// Apply an object's hints in atoms no other atom shares bytes with, and
/// return how many changed code and the rest, which `shared` atoms hold.
fn apply_object(
    out: &mut ImageMut<'_>,
    inputs: &HintInputs,
    oi: ObjectId,
    object: &MachoObject,
    shared: &FxHashSet<AtomId>,
) -> (usize, Option<Deferred>) {
    if object.optimization_hints.is_empty() || !any_within(inputs, oi, object) {
        return (0, None);
    }
    let mut applied = 0usize;
    let mut deferred = Vec::new();
    let code = code_ranges(object);
    let hints = &object.optimization_hints;
    // Redundant-page hints depend on their first ADRP surviving the other
    // rewrites. Two filtered passes preserve order without allocating.
    let order = (0..hints.len())
        .filter(|&index| hints[index].kind != LOH_ARM64_ADRP_ADRP)
        .chain((0..hints.len()).filter(|&index| hints[index].kind == LOH_ARM64_ADRP_ADRP));
    let mut last = None;
    for index in order {
        let hint = &hints[index];
        let Some(section) = placed(&mut last, inputs, &code, oi, hint.args[0]) else {
            continue;
        };
        if !section.output.is_some_and(|(field, _)| inputs.within.contains(&field)) {
            continue;
        }
        if !shared.is_empty() && shared.contains(&AtomId::new(oi, section.section)) {
            deferred.push(index);
            continue;
        }
        applied += usize::from(apply_hint(out, inputs, (hint.kind, hint.args), &section));
    }
    (applied, (!deferred.is_empty()).then_some(Deferred { code, hints: deferred }))
}

/// Apply one hint, whose instructions must all be in `section`, in order;
/// true if it changed code.
fn apply_hint(out: &mut ImageMut<'_>, inputs: &HintInputs, (kind, args): (u8, [u64; 3]), section: &Placed) -> bool {
    let HintInputs { out_secs, rebased_slots, .. } = *inputs;
    let out_len = out.len();
    let (Some(first), Some(second)) = (section.locate(out_len, args[0]), section.locate(out_len, args[1])) else {
        return false;
    };
    if second.pc <= first.pc {
        return false;
    }
    let third = || section.locate(out_len, args[2]).filter(|third| third.pc > second.pc);
    match kind {
        LOH_ARM64_ADRP_ADRP => relax_adrp_adrp(out, first.field, first.pc, second.field, second.pc),
        LOH_ARM64_ADRP_ADD => relax_adrp_add(out, first.field, first.pc, second.field),
        LOH_ARM64_ADRP_LDR => relax_adrp_ldr(out, first.field, first.pc, second.field, second.pc),
        LOH_ARM64_ADRP_ADD_LDR | LOH_ARM64_ADRP_ADD_STR => {
            let Some(third) = third() else {
                return false;
            };
            relax_adrp_add_memory(
                out,
                first.field,
                first.pc,
                second.field,
                third.field,
                third.pc,
                kind == LOH_ARM64_ADRP_ADD_LDR,
            )
        }
        LOH_ARM64_ADRP_LDR_GOT => {
            relax_adrp_ldr_got(out, out_secs, rebased_slots, first.field, first.pc, second.field, None)
        }
        LOH_ARM64_ADRP_LDR_GOT_LDR | LOH_ARM64_ADRP_LDR_GOT_STR => {
            let Some(third) = third() else {
                return false;
            };
            relax_adrp_ldr_got(
                out,
                out_secs,
                rebased_slots,
                first.field,
                first.pc,
                second.field,
                Some(GotTail { field: third.field, pc: third.pc, is_load: kind == LOH_ARM64_ADRP_LDR_GOT_LDR }),
            )
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn far_direct_address_uses_adrp_add() {
        let pc = 0x1_0000_0400;
        let target = 0x1_0030_0abc;
        assert!(encode_adr(pc, target, 8).is_none());
        let (adrp, add) = encode_adrp_add(pc, target, 8).unwrap();
        assert_eq!(adrp_page(adrp, pc).unwrap() + u64::from((add >> 10) & 0xfff), target);
        assert_eq!(adrp & 31, 8);
        assert_eq!((add >> 5) & 31, 8);
        assert_eq!(add & 31, 8);
    }

    #[test]
    fn mismatched_adrp_add_registers_are_not_relaxed() {
        let adrp_x10 = 0x9000_000a;
        let add_x8_x10 = 0x9100_0000 | (10 << 5) | 8;
        assert!(adrp_add_target(adrp_x10, 0x1_0000_0000, add_x8_x10).is_none());

        let store_w0_x8 = 0xb900_0100;
        let folded = fold_pageoff_into_memory(store_w0_x8, 0x1_0000_0004, false).unwrap();
        assert_eq!((folded >> 10) & 0xfff, 1);
    }

    #[test]
    fn relocation_fields_reject_truncated_output() {
        let mut output = [0u8; 7];
        let error = relocation_field(&mut output, 2, FieldWidth::EIGHT, "sample.o").err().unwrap();
        assert!(error.to_string().contains("outside the output"), "{error}");
    }
}
