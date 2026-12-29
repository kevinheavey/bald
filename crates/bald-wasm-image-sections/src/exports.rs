//! The rows of the export section, and the globals that hold exported addresses.
use crate::requested;
use anyhow::{Context, Result, bail, ensure};
use bald_wasm_binary::{Ref, binary::Pointer};
use bald_wasm_memory_types::FinalFunctions;
use bald_wasm_object::object::Object;
use bald_wasm_options::{Options, RuntimeExport, SyntheticGlobal};
use bald_wasm_patch::Patcher;
use hashbrown::HashMap;
use std::collections::BTreeSet;

pub(crate) const TABLE: &str = "__indirect_function_table";
pub(crate) const FLAG: &str = "__wasm_init_memory_flag";
pub(crate) const CTORS: &str = "__wasm_call_ctors";

/// The name of an export, the kind of thing and its index.
pub(crate) type Row = (String, u8, u32);
/// A packed type and an initial value.
pub(crate) type Global = (u32, Vec<u8>);

/// How the module's own globals hold addresses.
#[derive(Clone, Copy)]
pub(crate) struct Addresses {
    /// The imported globals, which come first.
    pub imported: u32,
    pub pointer_type: u8,
    pub memory64: bool,
    pub tls_base: u64,
}

impl Addresses {
    /// Add a global that starts with an address.
    pub(crate) fn push(
        self,
        globals: &mut Vec<Global>,
        address: u64,
        mutable: bool,
    ) -> Result<(), std::num::TryFromIntError> {
        let mut init = Vec::new();
        Pointer::checked(address, self.memory64)?.expression(&mut init);
        globals.push((u32::from(self.pointer_type) | (u32::from(mutable) << 8), init));
        Ok(())
    }

    /// Add a constant with an address, and return its index.
    pub(crate) fn constant(self, globals: &mut Vec<Global>, address: u64) -> Result<u32, std::num::TryFromIntError> {
        let id = self.imported + globals.len() as u32;
        self.push(globals, address, false)?;
        Ok(id)
    }
}

/// A symbol to export. Its value is an address or an index.
pub(crate) struct Exported {
    pub kind: u8,
    pub tls: bool,
    pub value: u64,
    /// The function that runs constructors around this one.
    pub wrapper: Option<u32>,
}

#[cold]
fn too_wide(name: &str) -> anyhow::Error {
    anyhow::anyhow!("export {name} address does not fit wasm32")
}

/// Export a symbol by its kind.
#[inline]
pub(crate) fn symbol(
    name: String,
    symbol: Exported,
    addresses: Addresses,
    globals: &mut Vec<Global>,
    rows: &mut Vec<Row>,
) -> Result<()> {
    let Exported { kind, tls, value, wrapper } = symbol;
    match kind {
        0 => rows.push((name, 0, wrapper.unwrap_or(value.try_into()?))),
        1 => {
            // As in wasm-ld, TLS exports are offsets from __tls_base,
            // with or without a per-thread TLS block.
            let value = if tls { value.wrapping_sub(addresses.tls_base) } else { value };
            let Ok(id) = addresses.constant(globals, value) else { return Err(too_wide(&name)) };
            rows.push((name, 3, id));
        }
        2 => rows.push((name, 3, value.try_into()?)),
        4 => rows.push((name, 4, value.try_into()?)),
        5 => rows.push((name, 1, value.try_into()?)),
        _ => bail!("unsupported export {name}"),
    }
    Ok(())
}

/// What is known about the exported symbols.
#[derive(Clone, Copy)]
pub(crate) struct Symbols<'c, 'a> {
    pub objects: &'c [Object<'a>],
    pub values: &'c bald_wasm_values::values::SymbolValues,
    pub wrapper_ids: &'c HashMap<Ref, u32>,
    pub addresses: Addresses,
}

impl Symbols<'_, '_> {
    fn each(self, exports: Vec<(String, Ref)>, globals: &mut Vec<Global>, rows: &mut Vec<Row>) -> Result<()> {
        for (name, r) in exports {
            let s = &self.objects[r.0].symbols[r.1];
            let value = *self.values.get(&r).context("missing export value")?;
            let wrapper = self.wrapper_ids.get(&r).copied();
            let exported = Exported { kind: s.kind, tls: s.flags & 0x100 != 0, value, wrapper };
            symbol(name, exported, self.addresses, globals, rows)?;
        }
        Ok(())
    }

    /// Export symbols in this order. `flag` is the address of the flag for initializing memory, and how many symbols
    /// come before it.
    pub(crate) fn export(
        self,
        mut exports: Vec<(String, Ref)>,
        flag: Option<(usize, u64)>,
        globals: &mut Vec<Global>,
        rows: &mut Vec<Row>,
    ) -> Result<()> {
        if let Some((before, address)) = flag {
            let after = exports.split_off(before);
            self.each(exports, globals, rows)?;
            let id = self.addresses.constant(globals, address)?;
            rows.push((FLAG.into(), 3, id));
            exports = after;
        }
        self.each(exports, globals, rows)
    }
}

/// Export memory. `taken` is whether another export has its name.
pub(crate) fn memory(name: Option<&str>, taken: bool, rows: &mut Vec<Row>) -> Result<()> {
    if let Some(name) = name {
        ensure!(!taken, "conflicting export name: {name}");
        rows.push((name.to_owned(), 2, 0));
    }
    Ok(())
}

/// Export the table of functions, if it should be. `symbol` is what else has its name.
pub(crate) fn table(
    table: Option<u32>,
    memory: Option<&str>,
    symbol: Option<Ref>,
    patcher: &Patcher<'_, '_>,
    rows: &mut Vec<Row>,
) -> Result<()> {
    let Some(table) = table else { return Ok(()) };
    ensure!(memory != Some(TABLE), "conflicting export name: {TABLE}");
    if let Some(r) = symbol {
        let same = patcher.inputs.objects()[r.0].symbols[r.1].kind == 5
            && patcher.values.get(&r).copied() == Some(u64::from(table));
        ensure!(same, "conflicting export name: {TABLE}");
    } else {
        rows.push((TABLE.into(), 1, table));
    }
    Ok(())
}

/// Export a function of the linker's, if there is one.
fn function(name: &str, id: Option<u32>, taken: &impl Fn(&str) -> bool, rows: &mut Vec<Row>) -> Result<()> {
    if let Some(id) = id {
        ensure!(!taken(name), "conflicting export name: {name}");
        rows.push((name.into(), 0, id));
    }
    Ok(())
}

/// Export the functions that a loader calls, and with --export-all the other ones that wasm-ld names.
pub(crate) fn functions(
    layout: &FinalFunctions,
    all: bool,
    taken: &impl Fn(&str) -> bool,
    rows: &mut Vec<Row>,
) -> Result<()> {
    function("__wasm_apply_data_relocs", layout.data_relocs_id, taken, rows)?;
    if all {
        function("__wasm_apply_global_relocs", layout.global_relocs_id, taken, rows)?;
        function("__wasm_start", layout.start_id, taken, rows)?;
        function("__wasm_init_memory", layout.init_memory_id(), taken, rows)?;
    }
    Ok(())
}

/// Export the function that runs constructors.
pub(crate) fn constructors(id: Option<u32>, memory: Option<&str>, rows: &mut Vec<Row>) -> Result<()> {
    let Some(id) = id else { return Ok(()) };
    ensure!(memory != Some(CTORS), "conflicting export name: {CTORS}");
    if !rows.iter().any(|(name, _, _)| name == CTORS) {
        rows.push((CTORS.into(), 0, id));
    }
    Ok(())
}

/// What is known about the exports for the program's runtime.
#[derive(Clone, Copy)]
pub(crate) struct Runtime<'c> {
    pub opts: &'c Options,
    pub init_tls: Option<u32>,
    /// Only given if nothing else exports it.
    pub table: Option<u32>,
    pub global_ids: &'c HashMap<SyntheticGlobal, u32>,
    pub imported: u32,
    /// Whether the inputs allow mutable globals.
    pub mutable_globals: bool,
}

impl Runtime<'_> {
    /// The kind and index of an export, if the module has it.
    fn target(self, export: RuntimeExport, globals: &[Global]) -> Result<Option<(u8, u32)>> {
        match export {
            RuntimeExport::InitTls => {
                Ok(Some((0, self.init_tls.context("__wasm_init_tls is exported but not defined")?)))
            }
            // The layout has reported an explicit export of no table.
            RuntimeExport::IndirectTable => Ok(self.table.map(|table| (1, table))),
            RuntimeExport::Global(global) => {
                let id = *self.global_ids.get(&global).context("missing synthetic global export")?;
                // Like wasm-ld, --export-all and --export-dynamic leave out the
                // mutable globals the linker makes (the stack pointer, the
                // shared-memory TLS base) unless the inputs allow mutable globals.
                let mutable = globals[id as usize].0 & 0x100 != 0;
                if mutable && !self.mutable_globals && !requested(self.opts, global.name()) {
                    return Ok(None);
                }
                Ok(Some((3, self.imported + id)))
            }
        }
    }

    pub(crate) fn export(
        self,
        exports: BTreeSet<RuntimeExport>,
        globals: &[Global],
        rows: &mut Vec<Row>,
    ) -> Result<()> {
        for export in exports {
            if let Some((kind, index)) = self.target(export, globals)? {
                rows.push((export.name().into(), kind, index));
            }
        }
        Ok(())
    }
}
