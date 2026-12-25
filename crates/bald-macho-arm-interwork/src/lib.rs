//! Veneers for ARMv7 branches between ARM and Thumb code of one image.
use anyhow::{Context, Result};
use bald_macho_arm::{
    ARM_TO_THUMB_SIZE, THUMB_TAIL_SIZE, arm_branch_disp, arm_to_thumb_entry, branch_bias, branch_opcode, is_thumb_tail,
    thumb_tail_entry,
};
use bald_macho_core::{Def, OutSec};
use bald_macho_ids::{AtomId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_reloc_target::SectionIndex;
use bald_macho_types::{ARM_RELOC_BR24, ARM_THUMB_32BIT_BRANCH, ARM_THUMB_RELOC_BR22};
use bald_parallel_write::image::ImageMut;
use rustc_hash::{FxHashMap, FxHashSet};

/// Whether `id` is a Thumb function this object defines.
pub fn defines_thumb(object: &MachoObject, id: SymbolId) -> bool {
    let symbol = &object.symbols[id.index()];
    symbol.is_defined_sect() && symbol.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0
}

/// Whether branch targets are Thumb code.
#[derive(Clone, Copy)]
pub struct Modes<'a> {
    pub objects: &'a [MachoObject<'a>],
    pub names: &'a ObjectNames,
    pub globals: &'a bald_macho_names::map::NameMap<Def>,
    pub sections: &'a SectionIndex<'a>,
}

impl Modes<'_> {
    /// A global takes the chosen copy's mode: a weak one's may differ.
    pub fn symbol(&self, object: ObjectId, id: SymbolId) -> bool {
        let own = &self.objects[object.index()];
        match self.globals.get(&self.names.get(InputSymbolId::new(object, id))) {
            Some(Def::Section { obj, value, .. }) if own.symbols[id.index()].is_ext() => {
                self.sections.is_thumb(*obj, *value)
            }
            _ => defines_thumb(own, id),
        }
    }

    /// The assembler leaves a local call's opcode as written: the mode of
    /// the function it names decides the opcode.
    pub fn address(&self, object: ObjectId, raw: u32, thumb: bool, operand: i64) -> bool {
        self.sections.mode(object, operand as u64).unwrap_or(thumb != is_blx(raw, thumb))
    }
}

fn is_blx(raw: u32, thumb: bool) -> bool {
    if thumb { raw & 0xd000_0000 == 0xc000_0000 } else { raw >> 28 == 15 }
}

/// The input address a branch at input address `site` holds.
pub fn branch_operand(raw: u32, thumb: bool, site: i64) -> i64 {
    let pc = site + branch_bias(thumb);
    (if thumb && is_blx(raw, thumb) { pc & !3 } else { pc }) + arm_branch_disp(raw, thumb)
}

/// The addend of a branch naming a symbol, at input address `site`. The
/// instruction stores it wrapped to the branch's range when its input
/// section exceeds that.
pub fn branch_addend(operand: i64, thumb: bool, site: i64) -> i64 {
    let (limit, mask) = if thumb { (0x0100_0000u32, 0xfe00_0000u32) } else { (0x0200_0000, 0xfc00_0000) };
    let source = site as u32;
    let wrap = if source > limit { source.wrapping_add(limit - 1) & mask } else { 0 };
    i64::from((operand as u32).wrapping_sub(wrap) as i32)
}

/// The veneers of branches between ARM and Thumb code of this image that
/// cannot switch state themselves: tail jumps, and conditional ARM calls.
#[derive(Default)]
pub struct Interwork {
    /// Each such branch's atom and relocation index, its veneer's offset,
    /// and whether it is the first to use that veneer, and so writes it.
    sites: Vec<((AtomId, u32), usize, bool)>,
    pub size: usize,
}

impl Interwork {
    /// Each branch's veneer address, and whether relocating that branch
    /// writes it, in a section at `base` led by `tails` import entries.
    pub fn place(&self, base: u64, tails: usize) -> FxHashMap<(AtomId, u32), (u64, bool)> {
        let base = base + (tails * THUMB_TAIL_SIZE) as u64;
        self.sites.iter().map(|&(site, offset, writes)| (site, (base + offset as u64, writes))).collect()
    }
}

/// Branches to `stubs` are left out: those have their own Thumb entries.
pub fn plan_interwork(sections: &[OutSec], modes: Modes<'_>, stubs: &FxHashSet<NameId>) -> Interwork {
    let mut plan = Interwork::default();
    let mut shared = FxHashMap::default();
    for &(atom, _) in sections.iter().flat_map(|section| &section.parts) {
        let object = &modes.objects[atom.object().index()];
        let section = &object.sections[atom.section().index()];
        let bytes = object.section_bytes(section);
        for (index, r) in section.relocs.iter().enumerate() {
            let thumb = match r.r_type() {
                ARM_RELOC_BR24 => false,
                ARM_THUMB_RELOC_BR22 | ARM_THUMB_32BIT_BRANCH => true,
                _ => continue,
            };
            // Most branches are calls, which switch state by themselves.
            let Some(raw) = bald_binary_read::read_u32_le(bytes, r.r_address as usize)
                .filter(|&raw| if thumb { is_thumb_tail(raw) } else { branch_opcode(raw, false, true).is_none() })
            else {
                continue;
            };
            let site = (section.addr + r.r_address as u64) as i64;
            let operand = branch_operand(raw, thumb, site);
            let (target_thumb, target) = if r.is_extern() {
                let id = SymbolId::from_raw(r.symbolnum());
                if object.symbols[id.index()].is_ext()
                    && stubs.contains(&modes.names.get(InputSymbolId::new(atom.object(), id)))
                {
                    continue;
                }
                (modes.symbol(atom.object(), id), branch_addend(operand, thumb, site))
            } else {
                (modes.address(atom.object(), raw, thumb, operand), operand)
            };
            if target_thumb == thumb {
                continue;
            }
            let next = plan.size;
            let offset = *shared.entry((atom.object(), r.r_info & 0x08ff_ffff, target, thumb)).or_insert(next);
            if offset == next {
                plan.size += if thumb { THUMB_TAIL_SIZE } else { ARM_TO_THUMB_SIZE };
            }
            plan.sites.push(((atom, index as u32), offset, offset == next));
        }
    }
    plan
}

/// Write the veneer at address `veneer`, for branches from `thumb` or ARM
/// code to the other kind at `dest`.
pub fn write_veneer(image: &mut ImageMut<'_>, sections: &[OutSec], thumb: bool, veneer: u64, dest: u64) -> Result<()> {
    let section = (sections.iter())
        .find(|section| veneer >= section.addr && veneer - section.addr < section.extent.allocated())
        .context("has no section")?;
    let at = section.offset as usize + (veneer - section.addr) as usize;
    if thumb {
        let code = thumb_tail_entry(veneer, dest).context("cannot reach its target")?;
        image[at..at + code.len()].copy_from_slice(&code);
    } else {
        let code = arm_to_thumb_entry(veneer, dest);
        image[at..at + code.len()].copy_from_slice(&code);
    }
    Ok(())
}
