use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_folds::Folds;
use bald_macho_name_map::NameMap;
use rustc_hash::FxHashSet;

use bald_macho_core::{MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, DylibOrdinal, InputSectionId, ObjectId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_names::NameId;
use bald_macho_read::hints::MachoLoh;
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

const NOP: u32 = 0xd503_201f;

/// An instruction a hint names, by its place in the output and its address.
#[derive(Clone, Copy)]
struct Place {
    field: usize,
    pc: u64,
}

/// The two or three instructions of a hint.
#[derive(Clone, Copy)]
struct Places {
    first: Place,
    second: Place,
    third: Option<Place>,
}

/// The code that hints are about, as [`carry_out`] needs it.
trait Code {
    /// Where the instructions at `args` are, if a hint may change them: the first two, or all three.
    fn locate(&mut self, args: [u64; 3], three: bool) -> Option<Places>;
    fn word(&self, place: Place) -> u32;
    fn put(&mut self, place: Place, word: u32);
    /// What the GOT slot at an address holds, if that is certain.
    fn pointer(&self, slot: u64) -> Option<u64>;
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
    #[inline(always)]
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

    /// Where the instruction at `address` is, if this section holds it and has this `output`.
    #[inline(always)]
    fn locate(&self, (field, pc): (u64, u64), out_len: usize, address: u64) -> Option<Place> {
        if address & 3 != 0 || address < self.start || address.checked_add(4)? > self.end {
            return None;
        }
        let offset = address - self.start;
        let field = usize::try_from(field.checked_add(offset)?).ok()?;
        if field.checked_add(4)? > out_len {
            return None;
        }
        Some(Place { field, pc: pc.checked_add(offset)? })
    }
}

fn adrp_page(instruction: u32, pc: u64) -> Option<u64> {
    if instruction & 0x9f00_0000 != 0x9000_0000 {
        return None;
    }
    let pages = bald_aarch64_encoding::adr_immediate(instruction);
    Some(((pc & !0xfff) as i64).wrapping_add(pages << 12) as u64)
}

/// How far `adr` and loads reach in bytes, and `adrp` in pages.
const REACH: i128 = 1 << 20;

fn within_reach(distance: i128) -> bool {
    (-REACH..REACH).contains(&distance)
}

fn encode_adr(pc: u64, target: u64, register: u32) -> Option<u32> {
    if register == 31 {
        return None;
    }
    let displacement = i128::from(target) - i128::from(pc);
    if !within_reach(displacement) {
        return None;
    }
    Some(bald_aarch64_encoding::patch_adr(0x1000_0000 | register, displacement as i64))
}

fn encode_adrp_add(pc: u64, target: u64, register: u32) -> Option<(u32, u32)> {
    if register == 31 {
        return None;
    }
    let pages = (i128::from(target & !0xfff) - i128::from(pc & !0xfff)) >> 12;
    if !within_reach(pages) {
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

/// `adrp; add` as an `adr`, after which the `add` does nothing.
fn short_adrp_add(adrp: u32, adrp_pc: u64, add: u32) -> Option<(u32, u32)> {
    let (register, target) = adrp_add_target(adrp, adrp_pc, add)?;
    Some((encode_adr(adrp_pc, target, register)?, NOP))
}

/// Whether the second `adrp` makes the page that the first left in the same register.
fn same_page(first: u32, first_pc: u64, second: u32, second_pc: u64) -> bool {
    if first & 31 == 31 || first & 31 != second & 31 {
        return false;
    }
    let Some(first_page) = adrp_page(first, first_pc) else {
        return false;
    };
    let Some(second_page) = adrp_page(second, second_pc) else {
        return false;
    };
    first_page == second_page
}

/// The log2 size of a load, and its opcode with an address relative to its own.
fn literal_form(instruction: u32) -> Option<(u32, u32)> {
    match instruction & 0xffc0_0000 {
        0xb940_0000 => Some((2, 0x1800_0000)),
        0xf940_0000 => Some((3, 0x5800_0000)),
        0xb980_0000 => Some((2, 0x9800_0000)),
        _ => None,
    }
}

/// The load `instruction` from its offset to `base`, with an address relative to its own.
fn literal_load(instruction: u32, pc: u64, base: u64) -> Option<u32> {
    let (scale, opcode) = literal_form(instruction)?;
    let target = base.checked_add((((instruction >> 10) & 0xfff) as u64) << scale)?;
    let displacement = i128::from(target) - i128::from(pc);
    if displacement & 3 != 0 || !within_reach(displacement) {
        return None;
    }
    let immediate = ((displacement >> 2) as u32) & 0x7ffff;
    Some(opcode | (immediate << 5) | (instruction & 31))
}

/// The log2 size of an access whose offset counts its size, and whether it is a load.
fn scaled_access(instruction: u32) -> Option<(u32, bool)> {
    match instruction & 0xffc0_0000 {
        0x3900_0000 => Some((0, false)),
        0x3940_0000 | 0x3980_0000 | 0x39c0_0000 => Some((0, true)),
        0x7900_0000 => Some((1, false)),
        0x7940_0000 | 0x7980_0000 | 0x79c0_0000 => Some((1, true)),
        0xb900_0000 => Some((2, false)),
        0xb940_0000 | 0xb980_0000 => Some((2, true)),
        0xf900_0000 => Some((3, false)),
        0xf940_0000 => Some((3, true)),
        0x3d00_0000 => Some((0, false)),
        0x3d40_0000 => Some((0, true)),
        0x7d00_0000 => Some((1, false)),
        0x7d40_0000 => Some((1, true)),
        0xbd00_0000 => Some((2, false)),
        0xbd40_0000 => Some((2, true)),
        0xfd00_0000 => Some((3, false)),
        0xfd40_0000 => Some((3, true)),
        0x3d80_0000 => Some((4, false)),
        0x3dc0_0000 => Some((4, true)),
        _ => None,
    }
}

/// An access whose offset counts its size, with another offset.
fn with_offset(instruction: u32, scale: u32, offset: u64) -> Option<u32> {
    let units = offset >> scale;
    if units << scale != offset || units > 0xfff {
        return None;
    }
    Some((instruction & !(0xfff << 10)) | ((units as u32) << 10))
}

/// Whether an access moves the integer register that holds its address. SIMD registers have a separate bank.
fn moves_base(instruction: u32) -> bool {
    instruction & (1 << 26) == 0 && instruction & 31 == (instruction >> 5) & 31
}

fn fold_pageoff_into_memory(instruction: u32, target: u64, is_load: bool) -> Option<u32> {
    let (scale, instruction_is_load) = scaled_access(instruction)?;
    if instruction_is_load != is_load {
        return None;
    }
    let low = target & 0xfff;
    // Removing a nonzero ADD changes Xn's value, which a store of Xn needs.
    if !is_load && low != 0 && moves_base(instruction) {
        return None;
    }
    let existing = u64::from((instruction >> 10) & 0xfff) << scale;
    with_offset(instruction, scale, low + existing)
}

/// `adrp; ldr` as a load relative to its own address, before which the `adrp` does nothing.
fn short_adrp_ldr(adrp: u32, adrp_pc: u64, load: u32, load_pc: u64) -> Option<(u32, u32)> {
    if adrp & 31 == 31 || (load >> 5) & 31 != adrp & 31 {
        return None;
    }
    let page = adrp_page(adrp, adrp_pc)?;
    Some((NOP, literal_load(load, load_pc, page)?))
}

/// `adrp; add` and an access.
fn short_adrp_add_memory(
    adrp: u32,
    adrp_pc: u64,
    add: u32,
    memory: u32,
    memory_pc: u64,
    is_load: bool,
) -> Option<(u32, u32, u32)> {
    let (register, target) = adrp_add_target(adrp, adrp_pc, add)?;
    if (memory >> 5) & 31 != register {
        return None;
    }
    if is_load && let Some(literal) = literal_load(memory, memory_pc, target) {
        return Some((NOP, NOP, literal));
    }
    Some((adrp, NOP, fold_pageoff_into_memory(memory, target, is_load)?))
}

/// The register and the slot of a load from the GOT.
fn got_slot(adrp: u32, adrp_pc: u64, load: u32) -> Option<(u32, u64)> {
    if load & 0xffc0_0000 != 0xf940_0000 {
        return None;
    }
    let register = adrp & 31;
    if register == 31 || load & 31 != register || (load >> 5) & 31 != register {
        return None;
    }
    let slot = adrp_page(adrp, adrp_pc)?.checked_add((((load >> 10) & 0xfff) as u64) << 3)?;
    Some((register, slot))
}

/// `adrp` and a GOT load that give an address of this image.
fn short_got(adrp_pc: u64, register: u32, target: u64) -> Option<(u32, u32)> {
    if let Some(adr) = encode_adr(adrp_pc, target, register) {
        return Some((adr, NOP));
    }
    encode_adrp_add(adrp_pc, target, register)
}

/// The same with an access through that address.
fn short_got_memory(
    adrp_pc: u64,
    register: u32,
    target: u64,
    memory: u32,
    memory_pc: u64,
    is_load: bool,
) -> Option<(u32, u32, u32)> {
    if memory & 0x3a00_0000 != 0x3800_0000 || (memory >> 5) & 31 != register {
        return None;
    }
    if is_load && let Some(literal) = literal_load(memory, memory_pc, target) {
        return Some((NOP, NOP, literal));
    }
    let (first, second) = short_got(adrp_pc, register, target)?;
    Some((first, second, memory))
}

/// The register and the address that `adrp` and a GOT load put into it.
fn got_target<C: Code>(code: &C, adrp: u32, adrp_pc: u64, load: u32) -> Option<(u32, u64)> {
    // A load already relaxed to `add` (no slot) names its target directly.
    if let Some(direct) = adrp_add_target(adrp, adrp_pc, load) {
        return Some(direct);
    }
    let (register, slot) = got_slot(adrp, adrp_pc, load)?;
    let target = code.pointer(slot)?;
    Some((register, target))
}

/// Whether the third instruction of a kind of hint has to be a load.
fn needs_load(kind: u8) -> bool {
    kind == LOH_ARM64_ADRP_ADD_LDR || kind == LOH_ARM64_ADRP_LDR_GOT_LDR
}

/// Whether a kind of hint is about three instructions.
fn has_three(kind: u8) -> bool {
    needs_load(kind) || kind == LOH_ARM64_ADRP_ADD_STR || kind == LOH_ARM64_ADRP_LDR_GOT_STR
}

/// Carry out one hint if that is possible, and say whether it was.
#[inline(always)]
fn carry_out<C: Code>(code: &mut C, kind: u8, args: [u64; 3]) -> bool {
    let Some(Places { first, second, third }) = code.locate(args, has_three(kind)) else {
        return false;
    };
    if second.pc <= first.pc {
        return false;
    }
    let (adrp, middle) = (code.word(first), code.word(second));
    if kind == LOH_ARM64_ADRP_ADRP {
        if !same_page(adrp, first.pc, middle, second.pc) {
            return false;
        }
        code.put(second, NOP);
        return true;
    }
    if let Some(third) = third {
        if third.pc <= second.pc {
            return false;
        }
        let (access, is_load) = (code.word(third), needs_load(kind));
        let new = if kind == LOH_ARM64_ADRP_ADD_LDR || kind == LOH_ARM64_ADRP_ADD_STR {
            short_adrp_add_memory(adrp, first.pc, middle, access, third.pc, is_load)
        } else {
            let Some((register, target)) = got_target(code, adrp, first.pc, middle) else {
                return false;
            };
            short_got_memory(first.pc, register, target, access, third.pc, is_load)
        };
        let Some((new_first, new_second, new_third)) = new else {
            return false;
        };
        code.put(first, new_first);
        code.put(second, new_second);
        code.put(third, new_third);
        return true;
    }
    let new = if kind == LOH_ARM64_ADRP_ADD {
        short_adrp_add(adrp, first.pc, middle)
    } else if kind == LOH_ARM64_ADRP_LDR {
        short_adrp_ldr(adrp, first.pc, middle, second.pc)
    } else if kind == LOH_ARM64_ADRP_LDR_GOT {
        let Some((register, target)) = got_target(code, adrp, first.pc, middle) else {
            return false;
        };
        short_got(first.pc, register, target)
    } else {
        None
    };
    let Some((new_first, new_second)) = new else {
        return false;
    };
    code.put(first, new_first);
    code.put(second, new_second);
    true
}

/// Carry out the hints that are about pages, or the others.
fn carry_out_some<C: Code>(code: &mut C, hints: &[MachoLoh], pages: bool) -> usize {
    let mut applied = 0usize;
    for hint in hints {
        if (hint.kind == LOH_ARM64_ADRP_ADRP) == pages && carry_out(code, hint.kind, hint.args) {
            applied += 1;
        }
    }
    applied
}

/// Carry out all hints, and count those that changed code.
fn carry_out_all<C: Code>(code: &mut C, hints: &[MachoLoh]) -> usize {
    // Redundant-page hints depend on their first ADRP surviving the other
    // rewrites.
    let groups = carry_out_some(code, hints, false);
    groups + carry_out_some(code, hints, true)
}

/// The code of an object in the output.
struct ObjectCode<'a, 'o> {
    out: ImageMut<'o>,
    inputs: &'a HintInputs<'a>,
    folds: &'a Folds,
    object: ObjectId,
    sections: Vec<(u64, u64, usize)>,
    last: Option<Placed>,
}

impl Code for ObjectCode<'_, '_> {
    #[inline(always)]
    fn locate(&mut self, args: [u64; 3], three: bool) -> Option<Places> {
        // Hints come function by function, so their section is mostly the last hint's.
        if self.last.as_ref().is_none_or(|last| args[0] < last.start || args[0] >= last.next) {
            self.last = Placed::find(self.inputs, &self.sections, self.object, args[0]);
        }
        let section = self.last.as_ref()?;
        let output = section.output?;
        if !self.inputs.within.contains(&output.0)
            || self.folds.contains_key(&AtomId::new(self.object, section.section))
        {
            return None;
        }
        let out_len = self.out.len();
        let first = section.locate(output, out_len, args[0])?;
        let second = section.locate(output, out_len, args[1])?;
        let third = if three { Some(section.locate(output, out_len, args[2])?) } else { None };
        Some(Places { first, second, third })
    }

    #[inline(always)]
    fn word(&self, place: Place) -> u32 {
        Le::get_at(&self.out[place.field..place.field + 4], 0)
    }

    #[inline(always)]
    fn put(&mut self, place: Place, word: u32) {
        Le::put_at::<u32>(&mut self.out, place.field, word);
    }

    fn pointer(&self, slot: u64) -> Option<u64> {
        // Only a slot dyld merely slides holds the load's result: an absolute
        // value stays put while the code moves, and dyld re-points a bound or
        // weak-bound slot at whichever definition wins.
        if !self.inputs.rebased_slots.contains(&slot) {
            return None;
        }
        let (field, section) = got_location(self.out.len(), self.inputs.out_secs, slot)?;
        if !section.is_section(bald_macho_types::SectionKind::Got) {
            return None;
        }
        let target = Le::get_at::<u64>(&self.out[field..field + 8], 0);
        (target != 0).then_some(target)
    }
}

/// Apply every object's safe ARM64 linker optimization hints, after
/// ordinary relocations. A hint rewrites instructions of one code atom,
/// reading only those and the finished GOT. A folded atom is placed at its
/// representative, whose own hints say the same of the same code: the folded
/// one's are left out, so that no two objects' hints share bytes. Only GOT
/// loads through `rebased_slots`, the slots holding an image address dyld
/// merely slides, are relaxed.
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
    folds: &Folds,
) -> usize {
    use rayon::prelude::*;
    par.iter(objects)
        .enumerate()
        .map(|(oi, object)| {
            // SAFETY: each object's hints access only instructions inside
            // its own placed code atoms that share no bytes, and GOT
            // slots, which no hint writes.
            let out = unsafe { ImageMut::from_shared(view) };
            apply_object(out, inputs, ObjectId::from_usize_unchecked(oi), object, folds)
        })
        .sum()
}

/// What every hint reads besides its own instructions.
pub struct HintInputs<'a> {
    pub out_secs: &'a [OutSec],
    pub placements: &'a MachoPlacements,
    pub rebased_slots: &'a FxHashSet<u64>,
    /// Where in the output the atoms whose hints apply start.
    pub within: std::ops::Range<u64>,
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

/// The code that an object's hints are about, unless there are none here.
#[inline]
fn object_code<'a, 'o>(
    out: ImageMut<'o>,
    inputs: &'a HintInputs<'a>,
    oi: ObjectId,
    object: &MachoObject,
    folds: &'a Folds,
) -> Option<ObjectCode<'a, 'o>> {
    if object.optimization_hints.is_empty() || !any_within(inputs, oi, object) {
        return None;
    }
    let sections = code_ranges(object);
    Some(ObjectCode { out, inputs, folds, object: oi, sections, last: None })
}

/// Apply an object's hints but those in folded atoms, and return how many
/// changed code.
fn apply_object(out: ImageMut<'_>, inputs: &HintInputs, oi: ObjectId, object: &MachoObject, folds: &Folds) -> usize {
    match object_code(out, inputs, oi, object, folds) {
        Some(mut code) => carry_out_all(&mut code, &object.optimization_hints),
        None => 0,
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
