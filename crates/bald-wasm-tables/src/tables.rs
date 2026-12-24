//! Table types and index assignment shared by final and relocatable output.

use crate::object::{Import, Object};
use crate::table_type::{INDIRECT, TableType};
use anyhow::{Result, ensure};
use bald_wasm_binary::Ref;
use hashbrown::HashMap;

/// Legacy calls have no table relocation. A partial link that also
/// needs explicit table symbols marks the ABI import no-strip to carry
/// this constraint across subsequent links.
pub fn keeps_indirect(o: &Object<'_>) -> bool {
    if !o.tables.iter().any(|t| t.name == INDIRECT) {
        return false;
    }
    o.symbols.iter().find(|s| s.kind == 5 && s.name == INDIRECT).is_none_or(|s| s.flags & 0x80 != 0)
}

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
pub struct Tables<'a> {
    pub imports: Vec<(Import<'a>, TableType)>,
    pub definitions: Vec<TableType>,
    pub values: HashMap<Ref, u32>,
    pub indirect: Option<u32>,
}
#[inline(always)]
fn shift_definitions<'a>(index: u32, values: impl Iterator<Item = &'a mut u32>) {
    for value in values.filter(|value| **value >= index) {
        *value += 1;
    }
}

impl<'a> Tables<'a> {
    pub fn layout(
        objects: &[Object<'a>],
        refs: &[Ref],
        type_maps: &[Vec<u32>],
        names: Option<&bald_wasm_import_names::ImportNames<'a>>,
        indirect: Option<(bool, TableType)>,
        shared: bool,
    ) -> Result<Self> {
        let mut out = Self { imports: vec![], definitions: vec![], values: HashMap::new(), indirect: None };
        if let Some((true, ty)) = &indirect {
            out.imports.push((Import { module: "env", name: INDIRECT, ty: 0 }, ty.clone()));
            out.indirect = Some(0);
        }
        // Table types with element references in the output type namespace.
        let output_type = |r: Ref, index: u32| -> Result<TableType> {
            let mut ty = objects[r.0].table_types[index as usize].clone();
            ty.element = bald_wasm_value_types::remap_value(ty.element, &type_maps[r.0])?;
            Ok(ty)
        };
        let mut imports = HashMap::new();
        let mut symbols = HashMap::<&str, u32>::new();
        for &r in refs {
            let o = &objects[r.0];
            let s = &o.symbols[r.1];
            if s.kind != 5 || !s.undefined() || s.name == INDIRECT {
                continue;
            }
            let mut import = o.tables[s.index as usize].clone();
            if let Some(&(_, _, module, name, _)) = names.and_then(|names| names.get(s.name)) {
                import.module = module;
                import.name = name.unwrap_or(import.name);
            }
            let ty = output_type(r, s.index)?;
            let key = (import.module, import.name, ty.clone());
            let index = if let Some(&index) = symbols.get(s.name) {
                // LLVM gives every table import the function table's minimum, so
                // limits differ between inputs; wasm-ld takes the first ones.
                let first = &out.imports[index as usize].1;
                let same = first.element == ty.element && first.wide == ty.wide;
                if !same {
                    return Err(bald_wasm_resolution::link::import_mismatch(objects, "table import type", refs, r));
                }
                index
            } else if let Some(&index) = imports.get(&key) {
                index
            } else {
                let index = out.imports.len() as u32;
                out.imports.push((import.clone(), ty.clone()));
                imports.insert(key, index);
                index
            };
            symbols.insert(s.name, index);
            out.values.insert(r, index);
        }
        // As in wasm-ld, a shared library also imports its public weak
        // tables, for the loader to override, while code uses its own.
        for &r in refs.iter().filter(|_| shared) {
            let s = &objects[r.0].symbols[r.1];
            if s.kind == 5 && !s.undefined() && s.weak() && !s.local() && s.flags & 4 == 0 && s.name != INDIRECT {
                out.imports.push((Import { module: "env", name: s.name, ty: 0 }, output_type(r, s.index)?));
            }
        }
        let mut definitions = HashMap::new();
        for &r in refs {
            let o = &objects[r.0];
            let s = &o.symbols[r.1];
            if s.kind != 5 {
                continue;
            }
            if s.name == INDIRECT {
                ensure!(s.undefined(), "reserved indirect function table must not be defined in input");
                if let Some(index) = out.indirect {
                    out.values.insert(r, index);
                }
            } else if !s.undefined() {
                let ty = output_type(r, s.index)?;
                let index = *definitions.entry((r.0, s.index)).or_insert_with(|| {
                    let index = (out.imports.len() + out.definitions.len()) as u32;
                    out.definitions.push(ty);
                    index
                });
                out.values.insert(r, index);
            }
        }
        if let Some((false, ty)) = indirect {
            // Legacy MVP objects pin the function table to index zero.
            // Explicit table symbols permit input tables to come first.
            let mut legacy = false;
            if !out.definitions.is_empty() && out.imports.is_empty() {
                for o in objects {
                    if pins_indirect(o)? {
                        legacy = true;
                        break;
                    }
                }
            }
            let index = out.imports.len() as u32;
            if legacy {
                shift_definitions(index, out.values.values_mut());
                out.indirect = Some(index);
                out.definitions.insert(0, ty);
            } else {
                out.indirect = Some(index + out.definitions.len() as u32);
                out.definitions.push(ty);
            }
            for &r in refs {
                let s = &objects[r.0].symbols[r.1];
                if s.kind == 5 && s.name == INDIRECT {
                    out.values.insert(r, out.indirect.unwrap());
                }
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod examples;
