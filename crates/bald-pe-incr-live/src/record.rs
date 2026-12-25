//! What a full link records for `super::reduce`.
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, Symbol};
use bald_pe_incr_collected::{Collected, Row};
use bald_pe_incr_record_types::Inputs;
use bald_pe_incr_state::state::name_key;
use rayon::prelude::*;

/// The definitions section GC left out of the image: a patch that needs one
/// lays its object out again (`super::reduce`).
pub fn collected(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> Collected<'static> {
    let p = inputs.prepared;
    // The names of an object that the image does not have.
    let missing = |oi: usize, select: fn(&Symbol) -> bool| {
        let object = &inputs.objects[oi];
        (object.symbols.iter().filter(move |symbol| select(symbol)))
            .map(|symbol| (symbol, object.symbol_name(symbol)))
            .filter(|(_, name)| !inputs.definitions.contains_key(name))
            .map(|(symbol, name)| (symbol, name_key(name)))
    };
    let row = |oi: usize, symbol: &Symbol| {
        let mut row =
            Row { owner: oi as u32, weak: symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL, ..Row::default() };
        if !row.weak {
            let si = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
            if !p.placements[oi].get(si)?.collected() {
                return None;
            }
            row.shared = matches!(p.comdats[oi][si],
                Some(bald_pe_comdat::Comdat::Leader { selection, .. }) if selection.is_any());
        }
        Some(row)
    };
    let defined = |symbol: &Symbol| match symbol.storage_class {
        IMAGE_SYM_CLASS_EXTERNAL => symbol.section_number > 0,
        class => class == IMAGE_SYM_CLASS_WEAK_EXTERNAL,
    };
    let undefined = |symbol: &Symbol| {
        symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number == 0 && symbol.value == 0
    };
    let objects = || par.iter(inputs.objects).enumerate().map(|(oi, _)| oi);
    let rows = objects()
        .flat_map_iter(|oi| missing(oi, defined).filter_map(move |(symbol, key)| Some((key, row(oi, symbol)?))));
    let references = objects().flat_map_iter(|oi| missing(oi, undefined).map(move |(_, key)| (key, oi as u32)));
    let mut table = Collected::record(rows.collect(), &references.collect::<Vec<_>>()).unwrap_or_default();
    let entries = objects().filter(|&oi| {
        let live = |si: usize| p.placements[oi].get(si).is_some_and(|placement| !placement.dropped());
        super::tables::entry(&inputs.objects[oi], &p.comdats[oi], p.gnu_ld, live)
    });
    table.enter(|_| true, entries.map(|oi| oi as u32).collect::<Vec<_>>());
    table
}
