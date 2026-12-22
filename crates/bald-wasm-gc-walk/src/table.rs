//! Choose the indirect table ABI after garbage collection.
use anyhow::{Result, bail};
use bald_wasm_instructions::Kind;
use bald_wasm_object::object::Object;
use bald_wasm_types::table_type::INDIRECT;
use bald_wasm_values::reachable::Reachable;

/// LLVM still writes a table32 placeholder for an object whose function
/// addresses are all in data, whatever its ABI. So only live code that indexes
/// a table32 shows the legacy ABI, and every other link has a table64.
pub fn wide(objects: &[Object<'_>], active: &[bool], live: &Reachable) -> Result<bool> {
    let selected = || objects.iter().enumerate().filter(|(oi, _)| active[*oi]);
    let mut legacy = None;
    for (oi, o) in selected().filter(|(_, o)| declares(o, false)) {
        if indexes_narrow(oi, o, live)? {
            legacy = Some(o);
            break;
        }
    }
    let Some(legacy) = legacy else { return Ok(true) };
    if let Some((_, wide)) = selected().find(|(_, o)| declares(o, true)) {
        bail!(
            "indirect function table width mismatch: table32 code in {} conflicts with table64 declaration in {}",
            legacy.name,
            wide.name
        );
    }
    Ok(false)
}

fn declares(o: &Object<'_>, wide: bool) -> bool {
    o.tables.iter().zip(&o.table_types).any(|(t, ty)| t.name == INDIRECT && ty.wide == wide)
}

fn indexes_narrow(oi: usize, o: &Object<'_>, live: &Reachable) -> Result<bool> {
    let mut found = false;
    for (_, chunk) in o.code.iter().enumerate().filter(|(ci, _)| live.contains(&(oi, *ci))) {
        // A legacy call_indirect has a type-index relocation even without
        // a table-number relocation. Data-only placeholders need no scan.
        if !o.relocs(chunk).iter().any(|r| matches!(r.kind, 6 | 20)) {
            continue;
        }
        bald_wasm_instructions::scan_table_uses(chunk.bytes, |operand| {
            found |= matches!(operand.kind, Kind::Table | Kind::TableUse)
                && (o.tables.get(operand.index as usize))
                    .is_some_and(|t| t.name == INDIRECT && !o.table_types[operand.index as usize].wide);
            Ok(())
        })?;
        if found {
            break;
        }
    }
    Ok(found)
}
