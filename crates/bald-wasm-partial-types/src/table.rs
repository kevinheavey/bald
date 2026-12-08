//! Coordinates of functions assigned to the ABI table in a partial object.
use bald_wasm_output_kind::table::Extent;
use bald_wasm_values::values::TableIndices;

pub struct FunctionSlots {
    offsets: TableIndices,
    extent: Extent,
}

impl FunctionSlots {
    pub fn new(functions: &[u64], base: u64, table64: bool) -> Result<Self, &'static str> {
        let extent = Extent::new(base, functions.len() as u64, table64)?;
        Ok(Self { offsets: TableIndices::new(functions, 0), extent })
    }

    pub fn extent(&self) -> Extent {
        self.extent
    }

    pub fn relocation(&self, function: u64, kind: u8) -> Option<u64> {
        self.extent.relocation(*self.offsets.get(function)?, kind)
    }
}
