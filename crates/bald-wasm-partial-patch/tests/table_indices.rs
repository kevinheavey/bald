use bald_wasm_object::object::relocations::{Representation, Wide};
use bald_wasm_object::object::{Chunk, Object, Reloc, Symbol};
use bald_wasm_partial_patch::Patcher;
use bald_wasm_partial_types::Resolution;
use bald_wasm_values::values::{IndexedValues, ResolutionCache};
use hashbrown::HashMap;

#[test]
fn a_missing_function_table_entry_returns_a_checked_error_for_each_form() {
    for kind in [1, 2, 12, 18, 19, 24] {
        let relocation = Reloc { kind, offset: 0, index: 0, addend: 0 };
        let bytes = vec![0; relocation.width()];
        let mut chunk = Chunk::new(&bytes, 0);
        chunk.relocs = 0..1;
        let objects = [Object {
            symbols: vec![Symbol { kind: 0, flags: 2, index: 0, offset: 0, size: 0, alignment: 0, name: "f" }],
            code: vec![chunk],
            relocations: Wide::finish(vec![relocation]),
            ..Object::default()
        }];
        let resolution = Resolution { canonical: Default::default(), cache: ResolutionCache::new([1]) };
        let ids = IndexedValues::from_entries([1], [((0, 0), 0)]);
        let values = IndexedValues::from_entries([1], [((0, 0), 7)]);
        let addresses = IndexedValues::new([0]);
        let offsets = IndexedValues::new([0]);
        let empty = HashMap::new();
        let selected = bald_wasm_object::numbering::Selected::new(&objects, &[true]).unwrap();
        let numbering = selected.intern(|_, _| {}).unwrap();
        let patcher = Patcher {
            replan: None,
            inputs: numbering.view(),
            resolution: &resolution,
            symbol_ids: &ids,
            got: &empty,
            values: &values,
            table_slots: &bald_wasm_partial_types::table::FunctionSlots::new(&[], 0, false).unwrap(),
            code_starts: &HashMap::new(),
            code_locations: &HashMap::new(),
            segment_addresses: &addresses,
            segment_offsets: &offsets,
            section_offsets: &HashMap::new(),
        };
        let error = patcher.code(0, 0).unwrap_err();
        assert!(format!("{error:#}").contains("missing function table index"), "kind={kind}: {error:#}");
    }
}
