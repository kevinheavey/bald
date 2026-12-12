pub mod table;
use bald_wasm_binary::Ref;
use bald_wasm_object::object::{Import, Object};
use bald_wasm_values::values::{IndexedValues, ResolutionCache};
use hashbrown::HashMap;
use std::collections::BTreeSet;

pub struct Resolution<'a> {
    pub canonical: bald_wasm_definitions::definitions::Definitions<'a>,
    pub cache: ResolutionCache,
}
impl Resolution<'_> {
    pub fn resolve(&self, objects: &[Object<'_>], r: Ref) -> Ref {
        self.cache.resolve(r, || {
            let s = &objects[r.0].symbols[r.1];
            if s.local() || s.kind == 3 { r } else { self.canonical[s.name] }
        })
    }
}
/// Symbol tags eligible for partial imports. The wire tag of a global is 3.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ImportKind {
    Function = 0,
    Global = 2,
    Tag = 4,
}

#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct MemoryWidth(pub bool);
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct TableWidth(pub bool);

impl MemoryWidth {
    #[inline]
    pub fn data_offset(self, out: &mut Vec<u8>, base: u64) {
        bald_wasm_binary::binary::pointer(out, base, self.0);
    }
}
impl TableWidth {
    #[inline]
    pub fn element_offset(self, out: &mut Vec<u8>, base: u64) {
        bald_wasm_binary::binary::pointer(out, base, self.0);
    }
}

pub struct Plan<'view, 'a> {
    pub live: Vec<(usize, &'view Object<'a>)>,
    pub memory64: MemoryWidth,
    pub need_table: bool,
    pub table64: TableWidth,
    pub features: BTreeSet<String>,
    pub types: bald_wasm_types::types::TypeGroups,
    pub type_maps: Vec<Vec<u32>>,
    pub resolution: Resolution<'a>,
    pub refs: Vec<Ref>,
    pub extra_flags: HashMap<Ref, u32>,
    pub tables: bald_wasm_tables::tables::Tables<'a>,
    pub symbol_ids: IndexedValues<u32>,
    pub functions: Vec<Ref>,
    pub globals: Vec<Ref>,
    pub tags: Vec<Ref>,
    pub imports: Vec<(ImportKind, Import<'a>)>,
    pub counts: [u32; 6],
    pub values: IndexedValues<u32>,
    pub got: HashMap<Ref, u32>,
    pub function_ids: IndexedValues<u32>,
    pub global_ids: IndexedValues<u32>,
    pub tag_ids: IndexedValues<u32>,
    pub data_layout: bald_wasm_segments::segments::Partial,
    pub passive_elements: Vec<(usize, usize, &'view bald_wasm_const_expr::Element)>,
    pub element_ids: HashMap<Ref, u32>,
    pub code_locations: HashMap<Ref, bald_wasm_compress::compress::Location>,
}

#[test]
fn partial_offsets_keep_separate_widths() {
    assert_eq!(size_of::<(ImportKind, Import<'_>)>(), size_of::<(u8, Import<'_>)>());
    for wide in [false, true] {
        let mut data = vec![];
        let mut element = vec![];
        MemoryWidth(wide).data_offset(&mut data, 0);
        TableWidth(!wide).element_offset(&mut element, 0);
        assert_eq!((data[0], element[0]), if wide { (0x42, 0x41) } else { (0x41, 0x42) });
    }
}
