//! Checked reader for LLVM's serialized IRSymtab storage layout.
//! This is LLVM's existing format number, not a Bald protocol version.
use crate::wasm_metadata::Metadata;
use anyhow::{Result, ensure};
use bald_llvm_irsymtab::{has_symbol_layout, range, word};
use bald_llvm_lto_types::ModuleMetadata;
use std::borrow::Cow;

fn compatible(table: &[u8], strings: &[u8], producer: &[u8], modules: usize) -> Result<bool> {
    // Unknown or missing layouts and producers must go through LLVM's upgrade
    // path. Never infer symbol order from a table produced by another runtime.
    if !has_symbol_layout(table) {
        return Ok(false);
    }
    let Ok(actual_producer) = range::<4, 1>(table, strings) else {
        return Ok(false);
    };
    if actual_producer != producer || word(table, 16)? != modules {
        return Ok(false);
    }
    // LLVM trusts a table its own producer wrote, so it must be sound.
    ensure!(strings_in_bounds(table, strings), "malformed LLVM symbol table");
    Ok(true)
}

/// Whether every string the table names lies in `strings`, and every COMDAT
/// index names a COMDAT: LLVM reads a table its producer wrote unchecked.
fn strings_in_bounds(table: &[u8], strings: &[u8]) -> bool {
    let check = || -> Result<()> {
        // storage::Comdat {Name, SelectionKind}; storage::Symbol {Name,
        // IRName, ComdatIndex, Flags}; storage::Uncommon {CommonSize,
        // CommonAlign, COFFWeakExternFallbackName, SectionName}.
        let comdats = range::<20, 12>(table, table)?;
        for comdat in comdats.as_chunks::<12>().0 {
            range::<0, 1>(comdat, strings)?;
        }
        for symbol in range::<28, 24>(table, table)?.as_chunks::<24>().0 {
            range::<0, 1>(symbol, strings)?;
            range::<8, 1>(symbol, strings)?;
            let comdat = word(symbol, 16)?;
            ensure!(comdat == u32::MAX as usize || comdat < comdats.len() / 12, "COMDAT index out of range");
        }
        for uncommon in range::<36, 24>(table, table)?.as_chunks::<24>().0 {
            range::<8, 1>(uncommon, strings)?;
            range::<16, 1>(uncommon, strings)?;
        }
        Ok(())
    };
    check().is_ok()
}
/// Runtime hints need every name, including format-specific intrinsic entries
/// deliberately excluded from linker resolution metadata.
pub(super) fn names<'a>(
    table: &[u8],
    strings: &'a [u8],
    producer: &[u8],
    modules: usize,
) -> Result<Option<Vec<&'a [u8]>>> {
    if !compatible(table, strings, producer, modules)? {
        return Ok(None);
    }
    let symbols = range::<28, 24>(table, table)?;
    symbols
        .as_chunks::<24>()
        .0
        .iter()
        .map(|symbol| range::<0, 1>(symbol, strings))
        .collect::<Result<Vec<_>>>()
        .map(Some)
}

pub(super) fn read<'a>(
    table: &[u8],
    strings: &'a [u8],
    producer: &[u8],
    modules: usize,
) -> Result<Option<Metadata<'a>>> {
    if !compatible(table, strings, producer, modules)? {
        return Ok(None);
    }
    let module_records = range::<12, 12>(table, table)?;
    let symbols = range::<28, 24>(table, table)?;
    let triple = range::<44, 1>(table, strings)?;
    ensure!(!triple.is_empty(), "missing Wasm metadata target triple");
    let mut metadata = ModuleMetadata {
        adapter_symbols_ordered: true,
        triple: triple.to_vec(),
        linker_options: vec![],
        symbols: vec![],
    };
    for module in module_records.as_chunks::<12>().0 {
        let begin = word(module, 0)?;
        let end = word(module, 4)?;
        ensure!(begin <= end && end <= symbols.len() / 24, "invalid LLVM module symbol range");
        for symbol in symbols[begin * 24..end * 24].as_chunks::<24>().0 {
            let flags = word(symbol, 20)? as u32;
            // LLVM storage::Symbol::FlagBits: visibility=0..1, undefined=3,
            // weak=4, common=5, global=10, format-specific=11, executable=13.
            if flags & (1 << 10) == 0 || flags & (1 << 11) != 0 {
                continue;
            }
            let name = range::<0, 1>(symbol, strings)?;
            let weak = flags & (1 << 4) != 0;
            let attributes = if flags & (1 << 3) != 0 {
                // libLTO's own flags have no visibility here; a hidden
                // reference must not reach a library's definition.
                (if weak { 0x500 } else { 0x400 }) | if flags & 3 == 1 { 0x1000 } else { 0 }
            } else {
                let definition = if flags & (1 << 5) != 0 {
                    0x200
                } else if weak {
                    0x300
                } else {
                    0x100
                };
                let visibility = match flags & 3 {
                    0 => 0x1800,
                    1 => 0x1000,
                    2 => 0x2000,
                    _ => anyhow::bail!("invalid LLVM symbol visibility"),
                };
                definition | visibility
            };
            metadata.symbols.push((
                Cow::Borrowed(name),
                attributes
                    | if word(symbol, 16)? != u32::MAX as usize { crate::wasm_metadata::COMDAT } else { 0 }
                    | if word(symbol, 12)? == 0 {
                        // Only file-scope assembly defines a symbol without
                        // an IR name; LLVM calls it executable either way.
                        crate::wasm_metadata::FUNCTION | crate::wasm_metadata::DATA
                    } else if flags & (1 << 13) != 0 {
                        crate::wasm_metadata::FUNCTION
                    } else {
                        crate::wasm_metadata::DATA
                    },
            ));
        }
    }
    Ok(Some(metadata))
}

#[cfg(test)]
mod tests;
