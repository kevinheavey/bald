//! One local symbol's value, computed on demand.
//!
//! A thunk-planning layout is discarded once its plan is made, and planning
//! reads only its branch targets' values. Rather than assign every local of
//! every input, it asks for these alone.
//! This is the value `bald_layout_assign_locals` assigns to a local of a file
//! without IFUNCs when no section has relaxation deletions.
pub mod eager;

use bald_elf_abi::Sym;
use bald_input_types::{FileId, InputSectionId, InputSymbolId, ObjectFile, SectionId};
use bald_layout_assign_symbols::section_sym_value;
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
    if absolute {
        return None;
    }
    let (_, placement) = placed?;
    let section = placement.out_sec.output_section()?;
    Some(outsecs[section.index()].addr.wrapping_add(placement.offset).wrapping_add(value))
}

/// Local symbol `index` of `object` (input file `file_index`), which must be
/// `eligible`, in a layout without relaxation deletions.
pub fn value(layout: LocalLayout<'_, '_>, file_index: usize, object: &ObjectFile<'_>, index: usize) -> u64 {
    evaluate(layout, file_index, object, index).0
}

/// The section that symbol `index` lies in, and its place.
#[inline(always)]
fn placed<'a>(
    layout: LocalLayout<'a, '_>,
    file_index: usize,
    object: &ObjectFile<'_>,
    index: usize,
) -> Option<(SectionId, &'a Placement)> {
    let section = object.sym_real_section(index)?;
    let placement = layout.placements[file_index].get(section.index())?;
    Some((section, placement))
}

/// The address of a label in a rebuilt `.eh_frame` that still has a place.
#[inline(always)]
fn frame_label(
    layout: LocalLayout<'_, '_>,
    file_index: usize,
    placed: Option<(SectionId, &Placement)>,
    value: u64,
) -> Option<u64> {
    let (section, placement) = placed?;
    if placement.out_sec != EH_FRAME_SEC {
        return None;
    }
    let id = InputSectionId::new(FileId::from_usize_unchecked(file_index), section);
    layout.eh.label((layout.eh_sec, layout.outsecs), id, value)
}

/// The value of an absolute symbol, or of one in a section that keeps its place.
#[inline(always)]
fn section_address(
    layout: LocalLayout<'_, '_>,
    object: &ObjectFile<'_>,
    (file_index, index, symbol): (usize, usize, &Sym),
    placed: Option<(SectionId, &Placement)>,
) -> u64 {
    if let Some(address) = ordinary_address(layout.outsecs, placed, symbol.is_abs(), symbol.st_value) {
        return address;
    }
    let id = InputSymbolId::from_usize_unchecked(file_index, index);
    section_sym_value(object, id, placed, layout.outsecs, layout.merge, &Deletions::default()).unwrap_or(0)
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
    let placed = placed(layout, file_index, object, index);
    let dropped =
        placed.is_some_and(|(_, placement)| placement.out_sec == DROPPED || placement.out_sec == EH_FRAME_SEC);
    if symbol.is_undef() {
        return (0, placed, dropped);
    }
    if let Some(address) = frame_label(layout, file_index, placed, symbol.st_value) {
        return (address, placed, false);
    }
    // Without a placement only an absolute symbol can have a value.
    // Other missing sections would yield an error discarded by unwrap_or.
    if dropped || placed.is_none() && !symbol.is_abs() {
        return (0, placed, dropped);
    }
    let value = section_address(layout, object, (file_index, index, symbol), placed);
    (if object.elf32 { value & u64::from(u32::MAX) } else { value }, placed, false)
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
