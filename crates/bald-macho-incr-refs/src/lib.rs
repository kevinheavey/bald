//! Address requirements that a function-entry thunk cannot preserve.
#![forbid(unsafe_code)]

pub mod commons;
pub mod recorded;
pub mod sections;
pub mod slots;

#[cfg(test)]
mod weak_tests;

use bald_id::NonMaxU32;
use bald_macho_core::{Def, MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_incr_slots_state::weak_rank;
use bald_macho_incr_state::GlobalState;
use bald_macho_input::MachoObject;
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_patch_snapshot::record::{IncrementalSource, PatchSource};
use bald_macho_read::pairs::{Pairing, paired_relocations};
use bald_macho_types::{
    ARM64_RELOC_AUTHENTICATED_POINTER, ARM64_RELOC_BRANCH26, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12,
    ARM64_RELOC_UNSIGNED, CPU_TYPE_ARM64, RelocationInfo, X86_64_RELOC_BRANCH, X86_64_RELOC_GOT, X86_64_RELOC_GOT_LOAD,
    X86_64_RELOC_TLV, X86_64_RELOC_UNSIGNED,
};
use rustc_hash::{FxHashMap, FxHashSet};

/// External names used with a displacement in retained atoms. A jump at a
/// function's entry preserves its address, but not addresses relative to it.
/// Own unwind metadata is regenerated from the moved code and is excluded.
pub fn displaced(objects: &[MachoObject<'_>], names: &ObjectNames, keep: impl Fn(usize, usize) -> bool) -> NameSet {
    let mut result = NameSet::default();
    for (oi, object) in objects.iter().enumerate() {
        let arm = object.cputype == CPU_TYPE_ARM64;
        for (si, section) in object.sections.iter().enumerate() {
            if section.relocs.is_empty() || !keep(oi, si) {
                continue;
            }
            let metadata = section.is_section(bald_macho_types::SectionKind::EhFrame)
                || section.is_section(bald_macho_types::SectionKind::CompactUnwind);
            let bytes = object.section_bytes(section);
            for entry in paired_relocations(&section.relocs, object.cputype) {
                let (r, addend) = (entry.reloc, entry.addend());
                let paired = entry.pairing == Pairing::Minuend;
                let difference = matches!(entry.pairing, Pairing::Subtrahend(_));
                if !r.is_extern() {
                    continue;
                }
                let Some(symbol) = object.symbols.get(r.symbolnum() as usize) else {
                    continue;
                };
                if !symbol.is_ext() {
                    continue;
                }
                // Own symbol differences are re-relocated to the physical
                // body and never redirected through its public entry thunk.
                if symbol.is_defined_sect() && (metadata || (paired || difference) && !symbol.is_weak_def()) {
                    continue;
                }
                if requirement(arm, r, addend, bytes, paired || difference) == AddressRequirement::Body {
                    result.insert(names.get(InputSymbolId::from_indices_unchecked(oi, r.symbolnum() as usize)));
                }
            }
        }
    }
    result
}

#[derive(Debug, PartialEq, Eq)]
enum AddressRequirement {
    Entry,
    Body,
    IndirectSlot,
}

/// A thunk preserves an entry address. A direct load can read bytes even
/// in __text, and a difference mixes both operands with its addend.
#[inline]
fn requirement(arm: bool, r: RelocationInfo, explicit: i64, bytes: &[u8], difference: bool) -> AddressRequirement {
    use AddressRequirement::{Body, Entry, IndirectSlot};
    if difference {
        return Body;
    }
    let displaced = if arm {
        match r.r_type() {
            ARM64_RELOC_UNSIGNED => explicit != 0 || field(r, bytes).is_none_or(|v| v != 0),
            ARM64_RELOC_AUTHENTICATED_POINTER => explicit != 0 || field(r, bytes).is_none_or(|v| v as u32 != 0),
            ARM64_RELOC_PAGE21 | ARM64_RELOC_PAGEOFF12 => return Body,
            ARM64_RELOC_BRANCH26 => explicit != 0,
            _ => return IndirectSlot,
        }
    } else {
        match r.r_type() {
            X86_64_RELOC_UNSIGNED | X86_64_RELOC_BRANCH => field(r, bytes).is_none_or(|v| v != 0),
            X86_64_RELOC_GOT | X86_64_RELOC_GOT_LOAD | X86_64_RELOC_TLV => return IndirectSlot,
            _ => return Body,
        }
    };
    if displaced { Body } else { Entry }
}

fn field(r: RelocationInfo, bytes: &[u8]) -> Option<i64> {
    let at = usize::try_from(r.r_address).ok()?;
    let width = r.field_width();
    let field = bytes.get(at..at.checked_add(width)?)?;
    match width {
        4 => Some(i64::from(i32::from_le_bytes(field.try_into().ok()?))),
        8 => Some(i64::from_le_bytes(field.try_into().ok()?)),
        _ => None,
    }
}

/// Whether code contains a possible assembler-resolved address (x86 LEA,
/// local CALL, or ARM64 ADR/ADRP/BL). False positives only enlarge the dependency
/// closure; this conservative scan never modifies instruction bytes.
/// Executable status follows current output placements, including merged flags.
pub fn implicit_addresses(
    object: &MachoObject<'_>,
    oi: ObjectId,
    placements: &MachoPlacements,
    out_secs: &[OutSec],
) -> bool {
    let executable = |si| {
        placements
            .get(AtomId::new(oi, bald_macho_ids::InputSectionId::from_usize_unchecked(si)))
            .is_some_and(|p| out_secs[p.out_sec.index()].flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS != 0)
    };
    object.sections.iter().enumerate().any(|(si, atom)| {
        executable(si) && {
            let relocated = bald_code_addresses::relocation_sites(atom.relocs.iter().map(|r| r.r_address as usize));
            if object.cputype == CPU_TYPE_ARM64 {
                bald_code_addresses::arm64(object.section_bytes(atom), relocated)
            } else {
                bald_code_addresses::x86(object.section_bytes(atom), true, relocated)
            }
        }
    })
}

/// Objects whose source references must be relocated when a public address
/// follows its physical body. Losing weak copies are consumers as well.
pub fn consumers(
    state: &bald_macho_incr_state::StateView<'_>,
    replaced: &FxHashSet<u32>,
    globals: &FxHashSet<usize>,
) -> Vec<usize> {
    (0..state.object_count())
        .filter(|&index| {
            !replaced.contains(&(index as u32))
                && (state.refs(index).any(|global| globals.contains(&global))
                    || state.weak_copies(index).any(|(global, _)| globals.contains(&global)))
        })
        .collect()
}

// Share the existing external-reference walk. Record a weak name only after
// checking the selected definition's exact object, atom and value; this keeps
// aliases and losing weak definitions from marking a strong winner weak.
fn global_constraints(
    objects: &[MachoObject<'_>],
    names: &ObjectNames,
    globals: &NameMap<Def>,
    definer: impl Fn(NameId, &Def) -> Option<NonMaxU32>,
) -> (NameSet, NameSet) {
    let (mut outside, mut weak) = (NameSet::default(), NameSet::default());
    for (oi, object) in objects.iter().enumerate() {
        for (si, symbol) in object.symbols.iter().enumerate() {
            let external = !symbol.is_stab() && symbol.is_ext();
            let weak_def = symbol.is_weak_def();
            if !external && !weak_def {
                continue;
            }
            let name = names.get(InputSymbolId::from_indices_unchecked(oi, si));
            let Some(def) = globals.get(&name) else {
                continue;
            };
            if external && definer(name, def) != NonMaxU32::new(oi as u32) {
                outside.insert(name);
            }
            if weak_def
                && matches!(*def, Def::Section { obj, sect, value }
                    if obj.index() == oi && sect == object.sym_sect[si] && value == symbol.n_value)
            {
                weak.insert(name);
            }
        }
    }
    (outside, weak)
}

/// The flags that say, of each name with a weak copy, how good the best one
/// is, and whether there are others. That is not known if atoms were folded
/// into a copy, which then may have their alignment.
fn weak_ranks(source: &PatchSource<'_>, names: &ObjectNames) -> NameMap<u32> {
    let folded: FxHashSet<AtomId> = source.folds.iter().map(|(_, kept)| kept).collect();
    let mut ranks: NameMap<(Option<u8>, bool)> = NameMap::default();
    for (oi, object) in source.objects.iter().enumerate() {
        for si in 0..if object.has_weak_definitions { object.symbols.len() } else { 0 } {
            let Some(rank) = bald_macho_weak_rank::rank(object, si) else { continue };
            let name = names.get(InputSymbolId::from_indices_unchecked(oi, si));
            let (best, unlike) = ranks.entry(name).or_insert((Some(bald_macho_weak_rank::NONE), false));
            if object.is_lto_weak_loser(si) {
                *unlike = true;
            } else if folded.contains(&AtomId::from_indices_unchecked(oi, object.sym_sect[si].index())) {
                *best = None;
            } else {
                *best = best.map(|best| best.min(rank));
            }
        }
    }
    (ranks.into_iter())
        .map(|(name, (best, unlike))| {
            let flags = if unlike { weak_rank::UNLIKE } else { 0 };
            (name, weak_rank::with(flags, best.unwrap_or(bald_macho_weak_rank::NONE)))
        })
        .collect()
}

/// Record each global and the constraints its retained references require.
pub fn globals(source: &PatchSource<'_>, link: &IncrementalSource<'_>) -> Vec<GlobalState> {
    // The object defining each absolute name, which its definition does
    // not carry.
    let absolute: NameMap<u32> = (source.objects.iter().enumerate())
        .flat_map(|(object_index, object)| {
            (object.symbols.iter().enumerate()).filter(|(_, symbol)| symbol.is_ext() && symbol.is_absolute()).map(
                move |(symbol_index, _)| {
                    let name = link.object_names.get(InputSymbolId::new(
                        ObjectId::from_usize_unchecked(object_index),
                        SymbolId::from_usize_unchecked(symbol_index),
                    ));
                    (name, object_index as u32)
                },
            )
        })
        .collect();
    // Which object defines each name, and which names another object uses.
    let definer = |name: NameId, def: &Def| match def {
        Def::Section { obj, .. } => NonMaxU32::new(obj.get()),
        Def::Absolute { .. } => absolute.get(&name).copied().and_then(NonMaxU32::new),
        Def::Common { .. } => None,
    };
    let (seen_outside, weak_definitions) =
        global_constraints(&source.objects, &link.object_names, &link.globals, definer);
    let ranks = weak_ranks(source, &link.object_names);
    let tentative: NameSet = source
        .objects
        .iter()
        .enumerate()
        .flat_map(|(oi, object)| {
            object
                .symbols
                .iter()
                .enumerate()
                .filter(|(_, s)| s.is_common())
                .map(move |(si, _)| link.object_names.get(InputSymbolId::from_indices_unchecked(oi, si)))
        })
        .collect();
    let member = |object: u32| {
        let name = &source.objects[object as usize].name;
        name.ends_with(')') && name.contains('(')
    };
    let interior = displaced(&source.objects, &link.object_names, |oi, si| {
        let atom = AtomId::from_indices_unchecked(oi, si);
        source.placements.get(atom).is_some() && !source.folds.contains_key(&atom)
    });
    let private: FxHashSet<(NameId, u32)> = (source.objects.iter().enumerate())
        .flat_map(|(oi, object)| {
            (object.symbols.iter().enumerate())
                .filter(|(_, symbol)| !symbol.is_stab() && symbol.is_ext() && symbol.is_private_ext())
                .map(move |(si, _)| (link.object_names.get(InputSymbolId::from_indices_unchecked(oi, si)), oi as u32))
        })
        .collect();
    let mut globals: Vec<GlobalState> = (link.globals.iter())
        .map(|(&name, &def)| {
            let weak = weak_definitions.contains(&name);
            let definer = definer(name, &def);
            GlobalState {
                name: bald_macho_names::lossy_string(link.names.get(name)),
                addr: bald_macho_reloc_target::final_addr(&link.sections, &source.placements, &source.objects, def),
                definer,
                flags: ranks.get(&name).copied().unwrap_or(weak_rank::UNRANKED)
                    | if seen_outside.contains(&name) { GlobalState::SEEN_OUTSIDE } else { 0 }
                    | if weak { GlobalState::WEAK } else { 0 }
                    | if interior.contains(&name) { GlobalState::INTERIOR } else { 0 }
                    | if matches!(def, Def::Common { .. }) && tentative.contains(&name) {
                        GlobalState::COMMON
                    } else {
                        0
                    }
                    | if definer.is_some_and(|d| private.contains(&(name, d.get()))) {
                        GlobalState::PRIVATE
                    } else {
                        0
                    }
                    | if matches!(def, Def::Absolute { .. }) { GlobalState::ABSOLUTE } else { 0 }
                    | if definer.is_some_and(|d| member(d.get()))
                        && (link.import_ordinal.contains_key(&name)
                            || link.left_out_exports.contains(&name)
                            || tentative.contains(&name))
                    {
                        GlobalState::SUPPLIED
                    } else {
                        0
                    },
            }
        })
        .collect();
    // `-dead_strip` leaves out the absolute and tentative definitions nothing
    // live uses, but an edit may use one, or define the name again. Like any
    // dead definition's, their address is 0; a tentative one has no definer.
    if link.dead_strip {
        let absolute_names = &absolute;
        let tentative = tentative.iter().filter(|name| !absolute_names.contains_key(name)).map(|name| (name, None));
        let absolute = absolute.iter().map(|(&name, &object)| (name, NonMaxU32::new(object)));
        globals.extend(absolute.chain(tentative).filter(|(name, _)| !link.globals.contains_key(name)).map(
            |(name, definer)| GlobalState {
                name: bald_macho_names::lossy_string(link.names.get(name)),
                addr: 0,
                definer,
                flags: GlobalState::SEEN_OUTSIDE,
            },
        ));
    }
    globals.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    globals
}

/// Stable public entries and their command-line aliases. Physical source
/// addresses remain in placements for unwind, debug and function-start tables.
pub fn public_entries<'a>(
    names: &'a bald_macho_names::NameTable<'_>,
    thunks: impl Iterator<Item = (NameId, u64)>,
    aliases: &'a [(String, String)],
) -> FxHashMap<&'a [u8], u64> {
    let mut result: FxHashMap<&[u8], u64> = thunks.map(|(name, at)| (names.get(name), at)).collect();
    if !result.is_empty() {
        let aliases = aliases.iter().map(|(real, alias)| (real.as_bytes(), alias.as_bytes())).collect();
        let aliases = bald_macho_aliases::forward(aliases);
        loop {
            let before = result.len();
            for &(real, alias) in &aliases {
                if let Some(&at) = result.get(real) {
                    result.insert(alias, at);
                }
            }
            if result.len() == before {
                break;
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::{
        AddressRequirement::{Body, Entry, IndirectSlot},
        requirement,
    };
    use bald_macho_types::{
        ARM64_RELOC_BRANCH26, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12, RelocationInfo, X86_64_RELOC_BRANCH,
        X86_64_RELOC_GOT, X86_64_RELOC_SIGNED, X86_64_RELOC_SIGNED_1, X86_64_RELOC_SIGNED_2, X86_64_RELOC_SIGNED_4,
    };
    fn reloc(kind: u8) -> RelocationInfo {
        RelocationInfo { r_address: 0, r_info: (u32::from(kind) << 28) | (2 << 25) | (1 << 27) }
    }
    #[test]
    fn direct_reads_need_the_physical_body_even_at_offset_zero() {
        for kind in [X86_64_RELOC_SIGNED, X86_64_RELOC_SIGNED_1, X86_64_RELOC_SIGNED_2, X86_64_RELOC_SIGNED_4] {
            for offset in [0i32, -1, -2, -4, 8] {
                assert_eq!(requirement(false, reloc(kind), 0, &offset.to_le_bytes(), false), Body);
            }
        }
        for kind in [ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12] {
            assert_eq!(requirement(true, reloc(kind), 0, &0x9000_0008u32.to_le_bytes(), false), Body);
        }
    }
    #[test]
    fn calls_differences_and_slot_references() {
        let branch = reloc(X86_64_RELOC_BRANCH);
        assert_eq!(requirement(false, branch, 0, &[0; 4], false), Entry);
        assert_eq!(requirement(false, branch, 0, &[0; 4], true), Body);
        assert_eq!(requirement(false, branch, 0, &[1; 4], false), Body);
        assert_eq!(requirement(false, branch, 0, &[], false), Body);
        assert_eq!(requirement(false, reloc(X86_64_RELOC_GOT), 0, &[], false), IndirectSlot);
        let branch = reloc(ARM64_RELOC_BRANCH26);
        assert_eq!(requirement(true, branch, 0, &[1; 4], false), Entry);
        assert_eq!(requirement(true, branch, -8, &[1; 4], false), Body);
    }
}
