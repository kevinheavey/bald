//! The order of exports, as in wasm-ld.
use bald_wasm_image_sections::export_order::ExportOrder;
use bald_wasm_object::object::{Import, Object, Symbol};
use bald_wasm_options::Options;

fn symbol(name: &'static str, kind: u8) -> Symbol<'static> {
    Symbol { name, kind, flags: 0, index: 0, offset: 0, size: 0, alignment: 0 }
}

#[test]
fn bounds_follow_live_segment_order_with_adjacent_endpoints() {
    let opts = Options::default();
    let mut order = ExportOrder::new(&opts, &[], &[], Some(std::iter::empty()));
    order.section_order(["zz_sec", "zz_sec", "mm_sec", "aa_sec"].into_iter());
    let mut names =
        ["__stop_aa_sec", "__start_aa_sec", "__stop_mm_sec", "__stop_zz_sec", "__start_mm_sec", "__start_zz_sec"];
    names.sort_by_key(|name| order.rank(name));
    assert_eq!(
        names,
        ["__start_zz_sec", "__stop_zz_sec", "__start_mm_sec", "__stop_mm_sec", "__start_aa_sec", "__stop_aa_sec",]
    );
    // The repeated section has one rank.
    assert_eq!(order.rank("__start_aa_sec").1, 2);
    assert!(order.rank("__tls_base") < order.rank(names[0]));
}

#[test]
fn only_linker_made_table_follows_optional_symbols() {
    let opts = Options {
        table: bald_wasm_output_kind::table::Policy::Defined { export: true, growable: false },
        ..Options::default()
    };
    let native = Object { symbols: vec![symbol("go", 0)], ..Object::default() };
    let order =
        ExportOrder::new(&opts, std::slice::from_ref(&native), &[true], Some(["go", "__stop_aa_sec"].into_iter()));
    assert!(order.rank("go") < order.rank("__heap_base"));
    assert!(order.rank("__heap_base") < order.rank("__indirect_function_table"));
    assert!(order.rank("__tls_base") < order.rank("__indirect_function_table"));
    assert!(order.rank("__indirect_function_table") < order.rank("__start_items"));

    for modern in [false, true] {
        let object = Object {
            symbols: if modern {
                vec![symbol("go", 0), symbol("__indirect_function_table", 5)]
            } else {
                vec![symbol("go", 0)]
            },
            tables: vec![Import { module: "env", name: "__indirect_function_table", ty: 0 }],
            ..Object::default()
        };
        let objects = [object];
        let order = ExportOrder::new(&opts, &objects, &[true], Some(["go", "__stop_aa_sec"].into_iter()));
        assert!(order.rank("go") < order.rank("__indirect_function_table"));
        assert!(order.rank("__indirect_function_table") < order.rank("__heap_base"));
    }
}

#[test]
fn input_bound_definition_keeps_its_input_position() {
    let opts = Options::default();
    let objects = [Object { symbols: vec![symbol("__stop_aa_sec", 1), symbol("go", 0)], ..Object::default() }];
    let mut order = ExportOrder::new(&opts, &objects, &[true], Some(["go", "__stop_aa_sec"].into_iter()));
    order.section_order(["zz_sec", "aa_sec"].into_iter());
    assert!(order.rank("__stop_aa_sec") < order.rank("go"));
    assert!(order.rank("go") < order.rank("__start_zz_sec"));
}

#[test]
fn memory_flag_precedes_generated_bounds_but_not_input_definitions() {
    let opts = Options::default();
    let objects = [Object { symbols: vec![symbol("__stop_input", 1)], ..Object::default() }];
    let mut order = ExportOrder::new(&opts, &objects, &[true], Some(["go", "__stop_aa_sec"].into_iter()));
    order.section_order(["zz_sec", "aa_sec"].into_iter());
    let flag = order.rank("__wasm_init_memory_flag");
    assert!(order.rank("__stop_input") < flag);
    assert!(order.rank("__wasm_first_page_end") < flag);
    assert!(flag < order.rank("__start_zz_sec"));
    assert!(order.rank("__stop_aa_sec") < order.rank("__wasm_init_memory"));
}
