//! Local symbols in a losing COMDAT address the selected contribution.
use crate::RelocTargetContext;
use bald_coff::CoffObject;
use bald_coff_types::Symbol;
use bald_pe_comdat::Comdat;
use bald_pe_write_plan::RelocTarget;

#[cold]
pub(super) fn resolve(
    object: &CoffObject<'_>,
    symbol: &Symbol,
    context: &RelocTargetContext<'_, '_>,
) -> Option<RelocTarget> {
    let si = symbol.section_number as usize - 1;
    let placement = context.placements.get(si)?;
    if !placement.discarded() {
        return None;
    }
    let Some(Comdat::Leader { key, .. } | Comdat::LocalOnly { key }) = context.comdats.get(si)? else {
        return None;
    };
    let definition = context.definitions.get(key.name(object))?;
    let (oi, sym) = definition.source()?;
    let selected = context.objects.get(oi)?;
    let winner = selected.symbols.get(sym)?;
    let section = selected.sections.get(winner.section_number.wrapping_sub(1) as usize)?;
    let size = section.size_of_raw_data.max(section.virtual_size);
    let old = &object.sections[si];
    if symbol.value > size || symbol.value == size && symbol.value < old.size_of_raw_data.max(old.virtual_size) {
        return None;
    }
    // Leader values need not be zero, nor equal in the selected and losing
    // copies. Retarget the section base, then apply the local symbol offset.
    let base = definition.rva.checked_sub(u64::from(winner.value))?;
    Some(RelocTarget::image(base + u64::from(symbol.value), Some(definition.out)))
}
