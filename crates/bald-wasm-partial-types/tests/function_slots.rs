use bald_wasm_partial_types::table::FunctionSlots;

#[test]
fn dense_and_sparse_function_ids_keep_encounter_order() {
    for functions in [[11, 10], [u64::MAX, 7]] {
        let slots = FunctionSlots::new(&functions, 127, false).unwrap();
        assert_eq!(slots.extent().minimum(), 129);
        for (offset, &function) in functions.iter().enumerate() {
            for kind in [1, 2, 18, 19] {
                assert_eq!(slots.relocation(function, kind), Some(127 + offset as u64));
            }
            for kind in [12, 24] {
                assert_eq!(slots.relocation(function, kind), Some(offset as u64));
            }
        }
        assert_eq!(slots.relocation(0, 1), None);
    }
}

#[test]
fn partial_table_minimum_is_bounded_by_the_output_width() {
    let narrow = u64::from(u32::MAX);
    for (wide, last) in [(false, narrow), (true, u64::MAX)] {
        let slots = FunctionSlots::new(&[0], last - 1, wide).unwrap();
        assert_eq!(slots.extent().minimum(), last);
        assert!(FunctionSlots::new(&[0], last, wide).is_err());
    }
    assert_eq!(FunctionSlots::new(&[0], narrow, true).unwrap().extent().minimum(), narrow + 1);
}
