#![forbid(unsafe_code)]
mod merge;
pub mod strings;

use bald_wasm_options::Options;

use bald_wasm_object::object;

use bald_wasm_segments::segments;

use bald_wasm_values::values;
