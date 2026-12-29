//! The section that describes a module to a loader.
use crate::Prefix;
use anyhow::{Context, Result};
use bald_wasm_binary::{
    Ref,
    binary::{name, section},
};
use bald_wasm_index_sections::dylink;
use std::collections::BTreeMap;

/// Write the section if a loader needs it. Like wasm-ld, a non-PIC link that
/// leaves symbols to the loader still describes itself to it, with no
/// relocatable memory of its own.
pub(crate) fn write(input: &Prefix<'_, '_>, output: &mut Vec<u8>, p: &mut Vec<u8>) -> Result<()> {
    if input.opts.pic() || input.opts.import_dynamic() || !input.libraries.is_empty() {
        p.clear();
        describe(input, p)?;
        section(output, 0, p);
    }
    Ok(())
}

fn describe(input: &Prefix<'_, '_>, p: &mut Vec<u8>) -> Result<()> {
    let (opts, libraries) = (input.opts, input.libraries);
    let (memory_size, table_entries) = if opts.pic() {
        (input.data_end, input.table_size)
    } else {
        (0, input.table_size.saturating_sub(opts.module.table_base))
    };
    let memory_size = memory_size.try_into().context("dynamic memory exceeds dylink.0 size limit")?;
    name(p, "dylink.0");
    dylink::sizes(p, memory_size, alignment(input), table_entries.try_into()?);
    if !libraries.is_empty() {
        dylink::names(p, 2, libraries.len() as u32, libraries.iter().map(|library| library.name.as_str()));
    }
    let tls_exports = tls_exports(input);
    if !tls_exports.is_empty() {
        dylink::exports(p, tls_exports.len() as u32, tls_exports.iter().copied());
    }
    let weak = weak_imports(input);
    if !weak.is_empty() {
        let rows = weak.iter().map(|&((module, field), (flags, _))| (module, field, flags));
        dylink::imports(p, weak.len() as u32, rows);
    }
    if !opts.runtime_paths.is_empty() {
        let count = opts.runtime_paths.len().try_into()?;
        dylink::names(p, 5, count, opts.runtime_paths.iter().map(String::as_str));
    }
    Ok(())
}

/// The alignment (log2) of the module's memory.
fn alignment(input: &Prefix<'_, '_>) -> u32 {
    let (objects, active) = (input.inputs.objects(), input.inputs.active());
    let common = objects
        .iter()
        .enumerate()
        .filter(|(i, _)| active[*i])
        .flat_map(|(_, object)| object.symbols.iter())
        .filter_map(|s| s.common().then_some(s.alignment));
    // Threads agree through an atomic flag on who initializes the data. wasm-ld forgets its alignment,
    // so the flag traps if the loader places a library that has only bytes at an odd address.
    let flag = input.opts.pic() && input.opts.shared_memory() && input.function_layout.initializer.is_some();
    let data = input.data.iter().map(|&(oi, di)| objects[oi].data[di].alignment());
    data.chain(common).chain(flag.then_some(2)).max().unwrap_or(0)
}

/// The names and flags of the exports that are thread-local. LLVM's assembler marks other kinds of
/// symbol TLS too; as in wasm-ld, only exported data is listed.
fn tls_exports<'c>(input: &Prefix<'c, '_>) -> Vec<(&'c str, u32)> {
    let (opts, objects) = (input.opts, input.inputs.objects());
    let tls = |r: &Ref| {
        let s = &objects[r.0].symbols[r.1];
        s.kind == 1 && s.flags & 0x100 != 0
    };
    let mut tls_exports: Vec<_> = input.exports.iter().filter(|(_, r)| tls(r)).collect();
    // As in wasm-ld: in export order, with the symbol's own flags.
    if tls_exports.len() > 1 {
        let symbol = |r: &Ref| bald_wasm_wrap::wrap::output_name(opts, objects[r.0].symbols[r.1].name);
        let order = bald_wasm_export_order::ExportOrder::new(
            opts,
            objects,
            input.inputs.active(),
            Some(tls_exports.iter().map(|&(_, r)| symbol(r))),
        );
        tls_exports.sort_by_cached_key(|&(_, r)| order.rank(symbol(r)));
    }
    tls_exports.into_iter().map(|(name, r)| (name.as_str(), objects[r.0].symbols[r.1].flags)).collect()
}

/// The module and name of an import, and the flags and name of its symbol.
type Weak<'a> = ((&'a str, &'a str), (u32, &'a str));

/// The imports that a loader may leave out.
fn weak_imports<'a>(input: &Prefix<'_, 'a>) -> Vec<Weak<'a>> {
    let (opts, objects, active) = (input.opts, input.inputs.objects(), input.inputs.active());
    let mut weak = BTreeMap::new();
    // As in wasm-ld, one strong reference in any input makes a missing
    // symbol strong, whichever reference represents it. Built on first
    // use: most links import nothing weakly.
    let strong_names = std::cell::OnceCell::new();
    let strongly_referenced = |symbol: &str| {
        strong_names
            .get_or_init(|| {
                (objects.iter().zip(active))
                    .filter(|(_, active)| **active)
                    .flat_map(|(o, _)| &o.symbols)
                    .filter(|s| s.undefined() && !s.weak() && !s.local())
                    .map(|s| s.name)
                    .collect::<std::collections::HashSet<_>>()
            })
            .contains(symbol)
    };
    // A function imported only through GOT.func has no symbol of its
    // own in the output but, as in wasm-ld, still gets its import info.
    // A shared-library definition resolves an otherwise weak reference;
    // the loader must require that definition rather than allow it absent.
    for r in input.symbols.iter().chain(input.dynamic_got.keys()) {
        let sym = &objects[r.0].symbols[r.1];
        if !sym.weak()
            || !sym.undefined()
            || strongly_referenced(sym.name)
            || input.libraries.iter().any(|library| library.exports.contains_key(sym.name))
        {
            continue;
        }
        // A non-PIC link stubs weak undefined functions instead.
        if sym.kind == 0 && opts.pic() {
            let import = &objects[r.0].imports[sym.index as usize];
            weak.insert((import.module, import.name), (sym.flags, sym.name));
        }
        if sym.kind == 1 {
            // The loader resolves GOT entries by symbol name in env.
            weak.insert(("env", sym.name), (sym.flags, sym.name));
        }
    }
    // wasm-ld lists them in its symbol table's insertion order: where
    // the name first appears among the inputs.
    let mut weak: Vec<_> = weak.into_iter().collect();
    if weak.len() > 1 {
        let mut ranks: std::collections::HashMap<&str, (usize, usize)> =
            weak.iter().map(|(_, (_, symbol))| (*symbol, (usize::MAX, 0))).collect();
        for (oi, object) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
            for (si, symbol) in object.symbols.iter().enumerate().filter(|(_, s)| !s.local()) {
                if let Some(rank) = ranks.get_mut(symbol.name) {
                    *rank = (*rank).min(object.symbol_rank(oi, si));
                }
            }
        }
        weak.sort_by_key(|(_, (_, symbol))| ranks[symbol]);
    }
    weak
}
