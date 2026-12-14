//! Table types and index assignment shared by final and relocatable output.

use crate::object::{Import, Object};
use crate::table_type::{INDIRECT, TableType};
use anyhow::{Result, ensure};
use bald_wasm_binary::Ref;
use hashbrown::HashMap;

include!("keeps.rs");

include!("pins.rs");
include!("layout.rs");

#[cfg(any(kani, test))]
mod examples;
#[cfg(kani)]
mod proofs;
