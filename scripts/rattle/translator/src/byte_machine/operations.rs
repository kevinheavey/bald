//! Under a .rs root Rattle aliases core to std throughout that crate.
//! Re-export just the stock operations a hand-proved allocation transfer
//! needs. The dependency contains no function bodies, axioms or shims.
pub const NAME: &str = "rt_byte_operations";
pub const MANIFEST: &str = "byte-operations.json";
