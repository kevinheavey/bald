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
    // The commons' offsets, once a load needs one.
    let mut commons: Option<NameMap<u64>> = None;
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
                    let commons = commons.get_or_insert_with(|| {
                        synthetic.common_layout.iter().map(|&(name, offset, ..)| (name, offset)).collect()
                    });
                    let offset = commons.get(&name)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use bald_macho_core::Placement;
    use bald_macho_ids::OutputSectionId;
    use bald_macho_names::{NameTable, ObjectNamesBuilder};
    use bald_macho_types::{CPU_TYPE_ARM64, N_EXT, N_UNDF, Nlist64, RelocationInfo};

    #[test]
    fn far_commons_gain_slots() {
        // Minutes if each load looks for its common among them all.
        const COMMONS: usize = 100_000;
        const LOADS: usize = 5;
        let mut names = NameTable::default();
        let ids: Vec<NameId> =
            (0..COMMONS).map(|index| names.intern_unchecked(format!("_c{index}").as_bytes())).collect();
        let mut rows = ObjectNamesBuilder::default();
        let mut row = rows.start_object();
        ids.iter().for_each(|&id| row.push(id));
        let mut object = MachoObject::empty(CPU_TYPE_ARM64);
        object.symbols = (0..COMMONS)
            .map(|_| Nlist64 { n_strx: 0, n_type: N_UNDF | N_EXT, n_sect: 0, n_desc: 0, n_value: 8 })
            .collect();
        object.sections[0].relocs = (0..COMMONS * LOADS)
            .map(|load| {
                let kind = u32::from(bald_macho_types::ARM64_RELOC_GOT_LOAD_PAGE21) << 28;
                RelocationInfo { r_address: 0, r_info: (load % COMMONS) as u32 | 1 << 27 | kind }
            })
            .collect();
        // The last common is out of ADRP's reach.
        let outputs = [("__TEXT", 0x1000, 0x1000), ("__DATA", 0x2000, 1 << 34)].map(|(segment, addr, size)| OutSec {
            segname: segment.into(),
            sectname: String::new(),
            flags: 0,
            align_pow2: 0,
            extent: u64::into(size),
            addr,
            offset: 0,
            zerofill: false,
            reserved1: 0,
            reserved2: 0,
            parts: Vec::new(),
        });
        let common_layout = (ids.iter().enumerate())
            .map(|(index, &id)| (id, if index + 1 == COMMONS { 1 << 33 } else { 8 * index as u64 }, false, 0))
            .collect();
        let synthetic = SyntheticSections {
            tlvp: None,
            sectcreate: Vec::new(),
            unwind: None,
            objc_methname: None,
            objc_methname_base: 0,
            objc_stubs: None,
            objc_stubs_base: 0,
            objc_encoding: bald_macho_link_synthetics::ObjcEncoding::Arm64Full,
            objc_selrefs: None,
            objc_selrefs_base: 0,
            stubs: None,
            thumb_tails: None,
            got: None,
            common: Some(OutputSectionId::from_usize_unchecked(1)),
            common_layout,
        };
        let mut placements = MachoPlacements::new([1]);
        let text = Placement { out_sec: OutputSectionId::from_usize_unchecked(0), offset: 0 };
        placements.set(AtomId::from_indices_unchecked(0, 0), Some(text));
        let mut local = Default::default();
        let slots = Slots { imports: &[], local: &mut local };
        let objects = [object];
        let added = extend(&outputs, &placements, &objects, &rows.finish(), &NameMap::default(), &synthetic, slots);
        assert_eq!((added, local.names()), (1, &ids[COMMONS - 1..]));
    }
}
