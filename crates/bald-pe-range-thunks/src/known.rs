//! Exact same-output destinations, input definitions and the linker's own
//! import thunks; other destinations keep the conservative image-span
//! reservation until final RVAs resolve them.
use crate::{ImportThunks, Site, Target};
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_section_plan::SectionPlan;
use bald_pe_write_reloc::arm64_branch_offset_fits;
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Location {
    object: usize,
    section: usize,
    value: u32,
}

/// A destination planning can place: an input definition, or an import
/// thunk at this offset past the import thunks' base (`tail`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Destination {
    Input(Location),
    Import(u64),
}

#[derive(Clone, Copy)]
enum Definition {
    Missing,
    Input(Location),
    Ambiguous,
}

pub(super) fn targets(
    objects: &[CoffObject<'_>],
    sections: &SectionPlan<'_>,
    sites: &[Site<'_>],
    imports: &ImportThunks<'_>,
) -> Vec<Option<Destination>> {
    let mut wanted = FxHashMap::default();
    // A replacement script may override an input definition with an
    // assignment. Do not claim an exact external destination in that case.
    if sections.script_outputs.is_empty() {
        for site in sites {
            if let Target::Name(name, _) = site.target {
                wanted.insert(name, Definition::Missing);
            }
        }
    }
    if !wanted.is_empty() {
        for (oi, object) in objects.iter().enumerate() {
            for symbol in &object.symbols {
                if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
                    continue;
                }
                let Some(definition) = wanted.get_mut(object.symbol_name(symbol)) else {
                    continue;
                };
                let candidate = if symbol.section_number > 0 {
                    let section = symbol.section_number as usize - 1;
                    let Some(placement) = sections.placements[oi].get(section) else {
                        continue;
                    };
                    if placement.dropped() || placement.local_only {
                        continue;
                    }
                    Definition::Input(Location { object: oi, section, value: symbol.value })
                } else if symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE {
                    // Absolute definitions and explicit command assignments
                    // need the final symbol-election policy.
                    Definition::Ambiguous
                } else {
                    continue;
                };
                *definition = match (*definition, candidate) {
                    (Definition::Missing, candidate) => candidate,
                    (Definition::Input(prior), Definition::Input(next)) if prior == next => Definition::Input(prior),
                    _ => Definition::Ambiguous,
                };
            }
        }
    }
    sites
        .iter()
        .map(|site| match site.target {
            Target::Name(name, _) => match wanted.get(name) {
                Some(Definition::Input(location)) => Some(Destination::Input(*location)),
                // No input defines it: the linker's import thunk, if it has one.
                Some(Definition::Missing) => imports.offsets.get(name).map(|&offset| Destination::Import(offset)),
                _ => None,
            },
            Target::Local(object, symbol, _) => {
                let symbol = objects[object].symbols.get(symbol)?;
                let section = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
                let placement = sections.placements[object].get(section)?;
                (!placement.dropped()).then_some(Destination::Input(Location { object, section, value: symbol.value }))
            }
            Target::Absolute(..) | Target::Unique(_) => None,
        })
        .collect()
}

pub(super) fn reaches_with_margin(
    site: &Site<'_>,
    target: Option<Destination>,
    (sections, imports, tail): (&SectionPlan<'_>, &ImportThunks<'_>, u64),
    margin: u64,
) -> bool {
    let source = sections.placements[site.object][site.section];
    let (out, at) = match target {
        Some(Destination::Input(target)) => {
            let destination = sections.placements[target.object][target.section];
            (Some(destination.out), destination.off + u64::from(target.value))
        }
        Some(Destination::Import(offset)) => (imports.text, tail + offset),
        None => return false,
    };
    reaches_output(site, source, out, at, margin)
}

fn reaches_output(
    site: &Site<'_>,
    source: bald_pe_write_plan::Placement,
    out: Option<crate::OutputSectionId>,
    at: u64,
    margin: u64,
) -> bool {
    if out != Some(source.out) {
        return false;
    }
    let delta = i128::from(at) + i128::from(site.addend()) - i128::from(source.off) - i128::from(site.offset);
    fits_margin(delta, site.bits, margin)
}

#[inline(always)]
fn fits_margin(delta: i128, bits: u32, margin: u64) -> bool {
    i64::try_from(delta).is_ok_and(|delta| {
        arm64_branch_offset_fits(delta, bits)
            && i128::from(delta) >= -i128::from((1u64 << (bits - 1)).saturating_sub(margin))
            && i128::from(delta) < i128::from((1u64 << (bits - 1)).saturating_sub(margin))
    })
}

pub(super) fn reaches(
    site: &Site<'_>,
    target: Option<Destination>,
    plan: (&SectionPlan<'_>, &ImportThunks<'_>, u64),
) -> bool {
    reaches_with_margin(site, target, plan, 0)
}

#[cfg(kani)]
mod proofs;
