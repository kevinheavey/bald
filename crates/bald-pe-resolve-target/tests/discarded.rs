use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL, Symbol};
use bald_pe_placements::Placements;
use bald_pe_resolve_target::ignored_local;
use bald_pe_write_plan::Placement;

fn one(placement: Placement) -> Placements {
    [placement].into_iter().collect()
}

#[test]
fn ignored_locals_exclude_globals_absolute_live_and_collected_symbols() {
    let mut symbol = Symbol::placeholder();
    symbol.section_number = 1;
    symbol.storage_class = IMAGE_SYM_CLASS_STATIC;
    let mut placement = Placement { disposition: bald_pe_write_plan::Disposition::Discarded, ..Placement::default() };
    assert!(ignored_local(&symbol, &one(placement)));
    placement.disposition = bald_pe_write_plan::Disposition::Collected;
    assert!(!ignored_local(&symbol, &one(placement)));
    assert!(!ignored_local(&symbol, &one(Placement::default())));
    placement.disposition = bald_pe_write_plan::Disposition::Discarded;
    for class in [IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL] {
        symbol.storage_class = class;
        assert!(!ignored_local(&symbol, &one(placement)));
    }
    symbol.storage_class = IMAGE_SYM_CLASS_STATIC;
    for section in [-2, -1, 0, 2] {
        symbol.section_number = section;
        assert!(!ignored_local(&symbol, &one(placement)));
    }
}
