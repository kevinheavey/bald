use bald_coff::CoffObject;
use bald_pe_locations::{Locations, Site};
use bald_pe_names::Spelling;
use bald_test_support_pe::coff_object::{TEXT, coff_object, section, section_aux, sym};

#[test]
fn a_place_is_in_the_first_symbol_nearest_before_it() {
    let bytes = coff_object(
        &[section(".text", &[0xc3; 16], TEXT, &[]), section(".rdata", &[0; 16], TEXT, &[])],
        &[
            sym(".text", 0, 1, 3).aux(section_aux(16, 0, 0)),
            sym("late", 8, 1, 2),
            sym("first", 4, 1, 3),
            sym("second", 4, 1, 2),
            sym("label", 6, 1, 6),
            sym("undefined", 5, 0, 2),
            sym("data", 2, 2, 2),
        ],
        0x8664,
    );
    let objects = [CoffObject::parse("x.obj", &bytes).unwrap()];
    let locations = Locations::new(&objects, Spelling { i386: false, gnu: false, demangle: false });
    for (section, offset, name) in [
        (0, 0, ".text+0x0"),
        (0, 3, ".text+0x3"),
        (0, 4, "first"),
        (0, 7, "first"),
        (0, 8, "late"),
        (0, 99, "late"),
        (1, 1, ".rdata+0x1"),
        (1, 2, "data"),
    ] {
        assert_eq!(locations.enclosing(0, Site { section, offset }), name);
    }
}
