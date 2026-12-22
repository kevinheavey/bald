//! One local symbol's value, computed on demand.
//!
//! A thunk-planning layout is discarded once its plan is made, and planning
//! reads only its branch targets' values. Rather than assign every local of
//! every input, it asks for these alone.
//! This is the value `bald_layout_assign_locals` assigns to a local of a file
//! without IFUNCs when no section has relaxation deletions.
pub mod eager;

use bald_input_types::{FileId, InputSectionId, InputSymbolId, ObjectFile, SectionId};
use bald_layout_merge_types::{FragMap, OutputSection, OutputSectionId};
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, Placement};
use bald_layout_script_types::EhFrames;

/// The layout tables a local's value reads.
#[derive(Clone, Copy)]
pub struct LocalLayout<'a, 'link> {
    pub placements: &'a [&'link mut [Placement]],
    pub outsecs: &'a [OutputSection],
    pub merge: &'a [FragMap<'link>],
    pub eh: &'a EhFrames,
    pub eh_sec: Option<OutputSectionId>,
}

/// Whether `object`'s locals can be valued here, in a layout without
/// relaxation deletions: it has no IFUNC.
#[inline]
pub fn eligible(object: &ObjectFile<'_>) -> bool {
    !object.symbol_features.has_ifunc()
}

/// The eager walk and the thunk planner take this path when no
/// deletion moves a symbol. Absolute symbols and special placements
/// still go through `section_sym_value`.
#[inline(always)]
pub fn ordinary_address(
    outsecs: &[OutputSection],
    placed: Option<(SectionId, &Placement)>,
    absolute: bool,
    value: u64,
) -> Option<u64> {
    if !absolute
        && let Some((_, placement)) = placed
        && placement.out_sec.output_section().is_some()
    {
        Some(outsecs[placement.out_sec.output_index()].addr.wrapping_add(placement.offset).wrapping_add(value))
    } else {
        None
    }
}

/// Local symbol `index` of `object` (input file `file_index`), which must be
/// `eligible`, in a layout without relaxation deletions.
pub fn value(layout: LocalLayout<'_, '_>, file_index: usize, object: &ObjectFile<'_>, index: usize) -> u64 {
    evaluate(layout, file_index, object, index).0
}

/// Keep the physical placement for the eager symbol record. A rebuilt
/// frame label stays live only when the new frame table has its address.
#[inline(always)]
fn evaluate<'a>(
    layout: LocalLayout<'a, '_>,
    file_index: usize,
    object: &ObjectFile<'_>,
    index: usize,
) -> (u64, Option<(SectionId, &'a Placement)>, bool) {
    let symbol = &object.symbols[index];
    let undefined = symbol.is_undef();
    let placed = if let Some(section) = object.sym_real_section(index)
        && let Some(placement) = layout.placements[file_index].get(section.index())
    {
        Some((section, placement))
    } else {
        None
    };
    let dropped =
        placed.is_some_and(|(_, placement)| placement.out_sec == DROPPED || placement.out_sec == EH_FRAME_SEC);
    let mut value = 0;
    let mut frame_label = false;
    if !undefined
        && let Some((section, placement)) = placed
        && placement.out_sec == EH_FRAME_SEC
        && let Some(address) = layout.eh.label(
            (layout.eh_sec, layout.outsecs),
            InputSectionId::new(FileId::from_usize_unchecked(file_index), section),
            symbol.st_value,
        )
    {
        value = address;
        frame_label = true;
    }
    // Without a placement only an absolute symbol can have a value.
    // Other missing sections would yield an error discarded by unwrap_or.
    if !undefined && !dropped && (placed.is_some() || symbol.is_abs()) {
        value = if let Some(address) = ordinary_address(layout.outsecs, placed, symbol.is_abs(), symbol.st_value) {
            address
        } else {
            bald_layout_assign_symbols::section_sym_value(
                object,
                InputSymbolId::from_usize_unchecked(file_index, index),
                placed,
                layout.outsecs,
                layout.merge,
                &Deletions::default(),
            )
            .unwrap_or(0)
        };
        if object.elf32 {
            value &= u64::from(u32::MAX);
        }
    }
    (value, placed, dropped && !frame_label)
}

#[cfg(test)]
mod tests {
    use super::{DROPPED, EH_FRAME_SEC, OutputSectionId, Placement, SectionId, ordinary_address};
    use bald_layout_placement::MERGE_SEC;

    #[test]
    fn fallback_does_not_index_output_sections() {
        let section = SectionId::from_u32(1);
        assert_eq!(ordinary_address(&[], None, false, 9), None);
        for out_sec in [DROPPED, EH_FRAME_SEC, MERGE_SEC] {
            let placement = Placement { out_sec, offset: 12 };
            assert_eq!(ordinary_address(&[], Some((section, &placement)), false, 9), None);
        }
        let output = Placement { out_sec: OutputSectionId::from_u32(0).into(), offset: 12 };
        assert_eq!(ordinary_address(&[], Some((section, &output)), true, 9), None);
    }
}
