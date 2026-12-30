#![forbid(unsafe_code)]
use anyhow::{Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_binary::binary::{section, uint};
use bald_wasm_export_order::{ExportOrder, Rank};
use bald_wasm_index_sections as sections;
use bald_wasm_memory_types::{FinalFunctions, Initialization};
use bald_wasm_object::object::Object;
use bald_wasm_options::{RuntimeExport, SyntheticGlobal};
use hashbrown::HashSet;
use std::collections::{BTreeMap, BTreeSet};

mod elements;
mod exports;
mod globals;

pub struct Input<'ctx, 'a> {
    pub function_layout: &'ctx FinalFunctions,
    pub features: &'ctx BTreeSet<String>,
    pub synthetic_globals: Vec<(SyntheticGlobal, bool)>,
    pub stack_top: u64,
    pub memory64: bool,
    pub pointer_type: u8,
    pub tls_base: u64,
    pub tls_size: u64,
    /// The TLS block's alignment (log2), when the output has TLS data.
    pub tls_alignment: Option<u32>,
    pub live_globals: &'ctx [(usize, usize)],
    /// The symbols whose addresses are in globals of the module's own, in the order of these.
    pub own_addresses: &'ctx [Ref],
    pub data: &'ctx [Ref],
    pub code_offsets: &'ctx bald_wasm_compress::compress::locations::Locations,
    pub exports: BTreeMap<String, (usize, usize)>,
    pub wrapper_ids: &'ctx hashbrown::HashMap<Ref, u32>,
    pub global_imports: &'ctx Vec<bald_wasm_object::object::Import<'a>>,
    pub want_ctors: bool,
    pub runtime_exports: BTreeSet<RuntimeExport>,
    pub synthetic_global_ids: &'ctx hashbrown::HashMap<SyntheticGlobal, u32>,
    pub tables: &'ctx bald_wasm_tables::tables::Tables<'a>,
    pub table_functions: Vec<u64>,
    pub passive_elements: &'ctx Vec<(usize, usize, &'ctx bald_wasm_const_expr::Element)>,
    pub table64: bool,
    pub imports: &'ctx Vec<(bald_wasm_object::object::Import<'a>, u32)>,
    pub patcher: &'ctx bald_wasm_patch::Patcher<'ctx, 'a>,
}
/// Append these sections to `output`. `p` is scratch space.
pub fn emit(mut input: Input<'_, '_>, output: &mut Vec<u8>, p: &mut Vec<u8>) -> Result<(usize, u8)> {
    let exports = std::mem::take(&mut input.exports);
    let runtime_exports = std::mem::take(&mut input.runtime_exports);
    let addresses = exports::Addresses {
        imported: input.global_imports.len() as u32,
        pointer_type: input.pointer_type,
        memory64: input.memory64,
        tls_base: input.tls_base,
    };
    let mut globals = make_globals(&input, addresses)?;
    let export_rows = choose_exports(&input, exports, runtime_exports, addresses, &mut globals)?;
    let Input { function_layout, features, global_imports, tables, imports, patcher, .. } = input;
    let opts = patcher.opts;
    // As in wasm-ld, a mutable global crosses the module boundary only
    // with the mutable-globals feature. GOT entries are the loader's ABI.
    let constant = opts.diagnostics.check_features && !features.contains("mutable-globals");
    globals::check(constant, global_imports, &globals, &export_rows)?;
    write_globals(&globals, output, p);
    write_exports(&export_rows, output, p);
    write_start(function_layout, output, p);
    let elements = elements::Elements {
        passive: input.passive_elements,
        functions: &input.table_functions,
        table: tables.indirect,
        memory64: input.memory64,
        table64: input.table64,
    };
    elements.write(global_imports, imports.len() as u32 + function_layout.function_count, patcher, output, p)?;
    // Explicit exports and the entry retain unused ABI definitions. Automatic
    // export-all/dynamic rows publish their values without making them used.
    Ok((global_imports.len() + globals.len(), abi(opts, &export_rows)))
}

/// The globals that the module defines, except for exported addresses.
fn make_globals(input: &Input<'_, '_>, addresses: exports::Addresses) -> Result<Vec<exports::Global>> {
    let opts = input.patcher.opts;
    let initial = globals::Initial {
        stack_top: input.stack_top,
        table_base: opts.module.table_base,
        tls_base: input.tls_base,
        tls_size: input.tls_size,
        tls_alignment: input.tls_alignment,
        pic: opts.pic(),
        late_tls_base: opts.shared_memory() || opts.startup_tls_base(&input.synthetic_globals),
    };
    let mut globals = Vec::new();
    globals::own(&input.synthetic_globals, initial, addresses, &mut globals)?;
    globals::live(input.live_globals, input.code_offsets, input.patcher, &mut globals)?;
    globals::addresses(input.own_addresses, addresses, input.patcher, &mut globals)?;
    Ok(globals)
}

/// All exports in their order. The addresses of data go into new globals.
fn choose_exports(
    input: &Input<'_, '_>,
    exports: BTreeMap<String, Ref>,
    runtime_exports: BTreeSet<RuntimeExport>,
    addresses: exports::Addresses,
    globals: &mut Vec<exports::Global>,
) -> Result<Vec<exports::Row>> {
    let (patcher, layout) = (input.patcher, input.function_layout);
    let (opts, objects) = (patcher.opts, patcher.inputs.objects());
    let memory = opts.memory_interface.export();
    let mut rows = Vec::new();
    let taken = memory.is_some_and(|name| exports.contains_key(name) || runtime_exports.contains(name));
    exports::memory(memory, taken, &mut rows)?;
    // --export-all exports the table wasm-ld defines (not one imported).
    let export_table = opts.table.exported(opts.export_all);
    let symbol = exports.get(exports::TABLE).copied();
    exports::table(input.tables.indirect.filter(|_| export_table), memory, symbol, patcher, &mut rows)?;
    // As in wasm-ld, output exports its constructors only when asked: as
    // the entry (a shared library's default), or by name. Code calling
    // __wasm_call_ctors (a reactor's _initialize) does not export it.
    let asked = input.want_ctors && asks_for_constructors(opts);
    // As in wasm-ld, exports follow its symbol table's order, which also
    // numbers the globals that export data addresses.
    let ordered_exports = exports.len()
        + rows.iter().filter(|(_, kind, _)| *kind != 2).count()
        + runtime_exports.len()
        + usize::from(asked)
        + own_functions(layout, opts.export_all);
    let order = ExportOrder::of_exports(patcher, &exports, &runtime_exports, ordered_exports > 1, input.data);
    let exports = in_order(exports, &order, objects);
    let export_ranks: hashbrown::HashMap<String, _> =
        exports.iter().map(|(rank, (name, _))| (name.clone(), *rank)).collect();
    let taken = |name: &str| export_ranks.contains_key(name) || memory == Some(name);
    let symbols = exports::Symbols { objects, values: patcher.values, wrapper_ids: input.wrapper_ids, addresses };
    let flag = initialization_flag(layout).filter(|_| opts.export_all);
    ensure!(flag.is_none() || !taken(exports::FLAG), "conflicting export name: {}", exports::FLAG);
    // The flag is made by memory layout before section bounds. Both
    // export order and the globals carrying their addresses follow it.
    let flag = flag.map(|address| {
        let rank = order.rank(exports::FLAG);
        (exports.partition_point(|&(other, _)| other < rank), address)
    });
    let exports: Vec<_> = exports.into_iter().map(|(_, export)| export).collect();
    symbols.export(exports, flag, globals, &mut rows)?;
    exports::functions(layout, opts.export_all, &taken, &mut rows)?;
    exports::constructors(layout.ctors_id.filter(|_| asked), memory, &mut rows)?;
    let runtime = exports::Runtime {
        opts,
        init_tls: layout.tls_id,
        table: input.tables.indirect.filter(|_| !export_table),
        global_ids: input.synthetic_global_ids,
        imported: addresses.imported,
        mutable_globals: input.features.contains("mutable-globals"),
    };
    runtime.export(runtime_exports, globals, &mut rows)?;
    sort(&mut rows, &export_ranks, &order, input.wrapper_ids);
    Ok(rows)
}

fn write_globals(globals: &[exports::Global], output: &mut Vec<u8>, p: &mut Vec<u8>) {
    if !globals.is_empty() {
        p.clear();
        sections::globals(p, globals.len() as u32, globals.iter().map(|(ty, init)| (*ty, init.as_slice())));
        section(output, 6, p);
    }
}

fn write_exports(export_rows: &[exports::Row], output: &mut Vec<u8>, p: &mut Vec<u8>) {
    // As in wasm-ld, a module that exports nothing has no export section.
    if !export_rows.is_empty() {
        p.clear();
        let rows = export_rows.iter().map(|(name, kind, index)| (name.as_str(), *kind, *index));
        sections::exports(p, export_rows.len() as u32, rows);
        section(output, 7, p);
    }
}

/// The start function runs whichever of them exist.
fn write_start(layout: &FinalFunctions, output: &mut Vec<u8>, p: &mut Vec<u8>) {
    if let Some(start) = layout.start_id.or(layout.init_memory_id()).or(layout.global_relocs_id) {
        p.clear();
        uint(p, start);
        section(output, 8, p);
    }
}

/// The number of data segments, for code that copies from them. Like wasm-ld, a module without data has no such section.
pub fn write_data_count(count: u32, copies_data: bool, output: &mut Vec<u8>, p: &mut Vec<u8>) {
    if count != 0 && copies_data {
        p.clear();
        uint(p, count);
        section(output, 12, p);
    }
}

/// How many functions of the linker's own are exported, as far as an order needs to know.
fn own_functions(layout: &FinalFunctions, all: bool) -> usize {
    usize::from(layout.data_relocs_id.is_some())
        + usize::from(all && (layout.global_relocs_id.is_some() || layout.init_memory_id().is_some()))
}

fn asks_for_constructors(opts: &bald_wasm_options::Options) -> bool {
    opts.export_all || entry(opts, exports::CTORS) || requested(opts, exports::CTORS)
}

/// Put exports in the order of wasm-ld.
fn sort(
    export_rows: &mut [exports::Row],
    export_ranks: &hashbrown::HashMap<String, Rank>,
    order: &ExportOrder<'_, '_>,
    wrapper_ids: &hashbrown::HashMap<Ref, u32>,
) {
    let export_rank = |(name, kind, _): &(String, u8, u32)| {
        if *kind == 2 { (0, 0, 0) } else { export_ranks.get(name).copied().unwrap_or_else(|| order.rank(name)) }
    };
    if wrapper_ids.is_empty() {
        export_rows.sort_by_cached_key(export_rank);
    } else {
        let wrappers: HashSet<u32> = wrapper_ids.values().copied().collect();
        export_rows.sort_by_cached_key(|row| {
            // These two are not wrapped, but stand where wasm-ld has their wrappers.
            let wrapped = row.1 == 0
                && (wrappers.contains(&row.2)
                    || matches!(row.0.as_str(), "__wasm_init_tls" | "__wasm_apply_data_relocs"));
            (wrapped, export_rank(row))
        });
    }
}

/// The exported symbols in the order of their ranks.
fn in_order(
    exports: BTreeMap<String, Ref>,
    order: &ExportOrder<'_, '_>,
    objects: &[Object<'_>],
) -> Vec<(Rank, (String, Ref))> {
    let mut ranked = Vec::with_capacity(exports.len());
    for (name, r) in exports {
        ranked.push((order.symbol_rank(objects, r), (name, r)));
    }
    ranked.sort_by_key(|&(rank, _)| rank);
    ranked
}

/// The address of the flag that threads use to initialize memory once.
fn initialization_flag(layout: &FinalFunctions) -> Option<u64> {
    match layout.initializer?.action {
        Initialization::Shared { flag } => Some(flag),
        Initialization::Cooperative { .. } | Initialization::ImportedBss => None,
    }
}

fn entry(opts: &bald_wasm_options::Options, name: &str) -> bool {
    opts.module.entry.as_ref().is_some_and(|entry| entry == name)
}

/// Whether an option names this symbol for export.
fn requested(opts: &bald_wasm_options::Options, name: &str) -> bool {
    opts.exports.iter().any(|n| n == name) || opts.export_if_defined.iter().any(|n| n == name)
}

/// The names that the module's ABI gives a meaning, among the exports that were asked for.
fn abi(opts: &bald_wasm_options::Options, export_rows: &[exports::Row]) -> u8 {
    if !opts.emit_relocs {
        return 0;
    }
    export_rows
        .iter()
        .filter_map(|(name, _, _)| Some((name, bald_wasm_options::AbiSymbol::of(name, opts)?)))
        // An export list can name every symbol: search it for these few only.
        .filter(|(name, _)| entry(opts, name) || requested(opts, name))
        .fold(0, |mask, (_, abi)| mask | abi.bit())
}
