//! Allocate indirection only when the placed image proves a GOT load cannot relax.
use bald_macho_core::{Def, MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_link_synthetics::SyntheticSections;
use bald_macho_name_map::NameMap;
use bald_macho_names::{NameId, ObjectNames};
use rustc_hash::FxHashSet;

pub struct Slots<'a> {
    pub imports: &'a [NameId],
    pub local: &'a mut bald_macho_link_synthetics::LocalGot,
}

/// The common case needs no relocation walk or allocation. All targets in a
/// compact image are reachable (the assembler requires GOT_LOAD addends zero):
/// x86_64 reaches +-2 GiB, and arm64 more.
pub fn extend(
    outputs: &[OutSec],
    placements: &MachoPlacements,
    objects: &[MachoObject<'_>],
    names: &ObjectNames,
    globals: &NameMap<Def>,
    synthetic: &SyntheticSections,
    slots: Slots<'_>,
) -> usize {
    let begin = outputs.iter().map(|s| s.addr).min().unwrap_or(0);
    let end = outputs.iter().map(|s| s.addr.saturating_add(s.extent.allocated())).max().unwrap_or(0);
    if end.saturating_sub(begin) <= i32::MAX as u64 {
        return 0;
    }
    let mut seen: FxHashSet<_> =
        slots.local.names().iter().copied().zip(slots.local.owners().iter().copied()).collect();
    seen.extend(slots.imports.iter().map(|&name| (name, None)));
    let initial = slots.local.names().len();
    for (oi, object) in objects.iter().enumerate() {
        let object_id = ObjectId::from_usize_unchecked(oi);
        // Relocation types number differently per architecture.
        let arm64 = object.cputype == bald_macho_types::CPU_TYPE_ARM64;
        let got_load =
            if arm64 { bald_macho_types::ARM64_RELOC_GOT_LOAD_PAGE21 } else { bald_macho_types::X86_64_RELOC_GOT_LOAD };
        for (si, section) in object.sections.iter().enumerate() {
            let Some(place) = placements.get(AtomId::from_indices_unchecked(oi, si)) else {
                continue;
            };
            for r in &section.relocs {
                if !r.is_extern() || r.r_type() != got_load {
                    continue;
                }
                let symbol_id = SymbolId::from_raw(r.symbolnum());
                let symbol = &object.symbols[symbol_id.index()];
                let input = InputSymbolId::new(object_id, symbol_id);
                let name = names.get(input);
                let owner = (!symbol.is_ext()).then_some(input);
                if seen.contains(&(name, owner)) {
                    continue;
                }
                let own = symbol.is_defined_sect().then(|| Def::Section {
                    obj: object_id,
                    sect: object.sym_sect[symbol_id.index()],
                    value: symbol.n_value,
                });
                let resolved = globals.get(&name).copied();
                let definition = if symbol.is_weak_def() { resolved.or(own) } else { own.or(resolved) };
                let definition = definition.or_else(|| {
                    let common = synthetic.common?;
                    let (_, offset, _, _) = synthetic.common_layout.iter().find(|(n, ..)| *n == name)?;
                    Some(Def::Common { addr: outputs[common.index()].addr + offset })
                });
                let Some(definition) = definition else {
                    continue;
                };
                if matches!(definition, Def::Absolute { .. }) {
                    continue;
                }
                let target = bald_macho_reloc_target::final_addr(outputs, placements, objects, definition);
                let site = outputs[place.out_sec.index()].addr + place.offset + r.r_address as u64;
                // RIP-relative reaches +-2 GiB from the next instruction;
                // ADRP +-4 GiB of pages.
                let reachable = if arm64 {
                    let pages = (i128::from(target >> 12) - i128::from(site >> 12)).unsigned_abs();
                    pages < 1 << 20
                } else {
                    i32::try_from(i128::from(target) - i128::from(site + 4)).is_ok()
                };
                if reachable {
                    continue;
                }
                if seen.insert((name, owner)) {
                    slots.local.push(name, own.filter(|_| !symbol.is_weak_def()), owner);
                }
            }
        }
    }
    slots.local.names().len() - initial
}
