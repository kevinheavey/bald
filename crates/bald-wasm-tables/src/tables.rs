//! Table types and index assignment shared by final and relocatable output.

use crate::object::{Import, Object};
use crate::table_type::{INDIRECT, TableType};
use anyhow::{Result, ensure};
use bald_wasm_binary::Ref;
use hashbrown::HashMap;

include!("keeps.rs");

/// Only needed when another table could displace the ABI table. LLVM
/// also marks address-only imports no-strip, so that flag alone does not
/// imply an implicit call. A relocated table operand occupies five bytes.
pub fn pins_indirect(o: &Object<'_>) -> Result<bool> {
    if !keeps_indirect(o) {
        return Ok(false);
    }
    if !o.symbols.iter().any(|s| s.kind == 5) {
        return Ok(true);
    }
    for chunk in o.code.iter().filter(|c| !c.discarded) {
        if !o.relocs(chunk).iter().any(|r| r.kind == 6) {
            continue;
        }
        let mut pinned = false;
        bald_wasm_instructions::scan_table_uses(chunk.bytes, |operand| {
            if operand.kind == bald_wasm_instructions::Kind::TableUse
                && operand.end == operand.start + 1
                && operand.index == 0
                && o.tables[0].name == INDIRECT
            {
                pinned = true;
            }
            Ok(())
        })?;
        if pinned {
            return Ok(true);
        }
    }
    Ok(false)
}

include!("layout.rs");

#[cfg(any(kani, test))]
mod examples;
#[cfg(kani)]
mod proofs;
