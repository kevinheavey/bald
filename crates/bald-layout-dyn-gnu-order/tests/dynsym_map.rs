use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_dyn_gnu_order::map::reserve_map;
use bald_layout_types::DynsymMap;

#[test]
fn dense_and_sparse_symbol_maps_preserve_ids_holes_and_replacements() {
    for count in [63, 64, 65] {
        for globals in [count * 2, count * 2 + 1, count * 16] {
            let mut indexed = DynsymMap::default();
            reserve_map(&mut indexed, count, globals);
            let mut hashed = DynsymMap::default();
            for index in (0..count).rev().chain([0, count - 1]) {
                let global = GlobalId::from_usize_unchecked(index * 2);
                let dynamic = DynamicSymbolId::from_u32(index as u32 + 7);
                indexed.insert(global, dynamic);
                hashed.insert(global, dynamic);
            }
            for index in 0..globals {
                let global = GlobalId::from_usize_unchecked(index);
                assert_eq!(indexed.get(global), hashed.get(global));
                if hashed.get(global).is_some() {
                    assert_eq!(indexed.index(global), hashed.index(global));
                }
            }
            assert_eq!(matches!(indexed, DynsymMap::Dense(_)), count >= 64 && globals <= count * 2);
        }
    }
}
