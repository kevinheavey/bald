//! Table types and index assignment shared by final and relocatable output.

use crate::object::{Import, Object};
use crate::table_type::{INDIRECT, TableType};
use anyhow::{Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_import_names::{ImportNames, spelling};
use bald_wasm_values::numbers::intern;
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
    uses_first_table(o)
}

/// Whether code uses table 0 without a relocation, which is the ABI table.
fn uses_first_table(o: &Object<'_>) -> Result<bool> {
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

/// Refuse objects that use table 0 without a relocation for calls through function pointers, if that isn't the table of functions.
pub fn check_old(objects: &[Object<'_>], active: &[bool], indirect: Option<u32>) -> Result<()> {
    if indirect.unwrap_or(0) == 0 {
        return Ok(());
    }
    for (i, o) in objects.iter().enumerate() {
        ensure!(
            !active[i] || !pins_indirect(o)?,
            "object without reference-types conflicts with imported table: {}",
            bald_input_archive::display_name(&o.name)
        );
    }
    Ok(())
}

pub struct Tables<'a> {
    pub imports: Vec<(Import<'a>, TableType)>,
    pub definitions: Vec<TableType>,
    pub values: HashMap<Ref, u32>,
    pub indirect: Option<u32>,
}

/// The type of a table, with its element references in the output's type namespace.
fn output_type(objects: &[Object<'_>], type_maps: &[Vec<u32>], r: Ref, index: u32) -> Result<TableType> {
    let mut ty = objects[r.0].table_types[index as usize].clone();
    ty.element = bald_wasm_value_types::remap_value(ty.element, &type_maps[r.0])?;
    Ok(ty)
}

/// Number the tables that objects import after those in `imports`, where each first comes in `refs`. All references to one symbol have
/// one number.
fn define_imports<'a>(
    objects: &[Object<'a>],
    type_maps: &[Vec<u32>],
    refs: &[Ref],
    names: Option<&ImportNames<'a>>,
    imports: &mut Vec<(Import<'a>, TableType)>,
    values: &mut HashMap<Ref, u32>,
) -> Result<()> {
    let mut places = HashMap::new();
    let mut symbols = HashMap::<&str, u32>::new();
    for &r in refs {
        let o = &objects[r.0];
        let s = &o.symbols[r.1];
        if !s.undefined() || s.name == INDIRECT {
            continue;
        }
        let ty = output_type(objects, type_maps, r, s.index)?;
        let index = if let Some(&index) = symbols.get(s.name) {
            // LLVM gives every table import the function table's minimum, so
            // limits differ between inputs; wasm-ld takes the first ones.
            let first = &imports[index as usize].1;
            if first.element != ty.element || first.wide != ty.wide {
                return Err(bald_wasm_resolution::link::import_mismatch(objects, "table import type", refs, r));
            }
            index
        } else {
            let own = &o.tables[s.index as usize];
            let import = names.map_or_else(|| own.clone(), |names| spelling(names, s.name, own));
            let key = (import.module, import.name, ty.clone());
            let index = intern(&mut places, imports, key, || (import, ty));
            symbols.insert(s.name, index);
            index
        };
        values.insert(r, index);
    }
    Ok(())
}

/// Number each table that an object defines after the `base` imports, where it first comes in `refs`.
fn define(
    objects: &[Object<'_>],
    type_maps: &[Vec<u32>],
    refs: &[Ref],
    base: u32,
    definitions: &mut Vec<TableType>,
    values: &mut HashMap<Ref, u32>,
) -> Result<()> {
    let mut places = HashMap::new();
    for &r in refs {
        let s = &objects[r.0].symbols[r.1];
        if s.kind == 5 && !s.undefined() {
            ensure!(s.name != INDIRECT, "reserved indirect function table must not be defined in input");
            let ty = output_type(objects, type_maps, r, s.index)?;
            let place = intern(&mut places, definitions, (r.0, s.index), || ty);
            values.insert(r, base + place);
        }
    }
    Ok(())
}

/// The symbols of `refs` that are tables, in their order.
fn table_symbols(objects: &[Object<'_>], refs: &[Ref]) -> Vec<Ref> {
    let mut tables = vec![];
    for &r in refs {
        if objects[r.0].symbols[r.1].kind == 5 {
            tables.push(r);
        }
    }
    tables
}

/// As in wasm-ld, a shared library also imports its public weak tables, for the loader to override, while code uses its own.
fn import_weak<'a>(
    objects: &[Object<'a>],
    type_maps: &[Vec<u32>],
    tables: &[Ref],
    imports: &mut Vec<(Import<'a>, TableType)>,
) -> Result<()> {
    for &r in tables {
        let s = &objects[r.0].symbols[r.1];
        if !s.undefined() && s.weak() && !s.local() && s.flags & 4 == 0 && s.name != INDIRECT {
            let ty = output_type(objects, type_maps, r, s.index)?;
            imports.push((Import { module: "env", name: s.name, ty: 0 }, ty));
        }
    }
    Ok(())
}

/// Whether the table of functions comes before tables that objects define. Legacy MVP objects pin it to index zero. Explicit table symbols
/// permit input tables to come first.
fn functions_first(objects: &[Object<'_>], tables: &[Ref], imports: u32) -> Result<bool> {
    if imports == 0 && tables.iter().any(|r| !objects[r.0].symbols[r.1].undefined()) {
        for o in objects {
            if pins_indirect(o)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Give the number of the table of functions to the symbols that name it.
fn name_indirect(objects: &[Object<'_>], tables: &[Ref], index: u32, values: &mut HashMap<Ref, u32>) {
    for &r in tables {
        if objects[r.0].symbols[r.1].name == INDIRECT {
            values.insert(r, index);
        }
    }
}

impl<'a> Tables<'a> {
    pub fn layout(
        objects: &[Object<'a>],
        refs: &[Ref],
        type_maps: &[Vec<u32>],
        names: Option<&ImportNames<'a>>,
        indirect: Option<(bool, TableType)>,
        shared: bool,
    ) -> Result<Self> {
        let mut out = Self { imports: vec![], definitions: vec![], values: HashMap::new(), indirect: None };
        let mut own = None;
        match indirect {
            Some((true, ty)) => {
                out.imports.push((Import { module: "env", name: INDIRECT, ty: 0 }, ty));
                out.indirect = Some(0);
            }
            Some((false, ty)) => own = Some(ty),
            None => {}
        }
        // Few symbols are tables, so look for them once.
        let tables = table_symbols(objects, refs);
        define_imports(objects, type_maps, &tables, names, &mut out.imports, &mut out.values)?;
        import_weak(objects, type_maps, if shared { &tables } else { &[] }, &mut out.imports)?;
        let base = out.imports.len() as u32;
        let first = functions_first(objects, &tables, base)?;
        let (before, after) = if first { (own, None) } else { (None, own) };
        if let Some(ty) = before {
            out.indirect = Some(base);
            out.definitions.push(ty);
        }
        define(objects, type_maps, &tables, base, &mut out.definitions, &mut out.values)?;
        if let Some(ty) = after {
            out.indirect = Some(base + out.definitions.len() as u32);
            out.definitions.push(ty);
        }
        if let Some(index) = out.indirect {
            name_indirect(objects, &tables, index, &mut out.values);
        }
        Ok(out)
    }
}

#[cfg(test)]
mod examples;
