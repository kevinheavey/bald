#![forbid(unsafe_code)]
pub mod comdat;
pub mod link;
pub mod reorder;
pub mod rows;
pub mod winner;

use bald_wasm_definitions::definitions;

use bald_wasm_object::object;
