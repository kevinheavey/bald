#![forbid(unsafe_code)]
use anyhow::{Context, Result};
use bald_wasm_binary::binary::{name, section};
use bald_wasm_index_sections::{self as sections, Import, Item, dylink};
use std::collections::BTreeMap;

pub struct Prefix<'ctx, 'a> {
    pub opts: &'ctx bald_wasm_options::Options,
    pub inputs: bald_wasm_object::numbering::FinalInputs<'ctx, 'a>,
    pub data: &'ctx [(usize, usize)],
    pub function_layout: &'ctx bald_wasm_memory_types::FinalFunctions,
    pub data_end: u64,
    pub table_size: u64,
    pub libraries: &'ctx [bald_wasm_dso::dso::Library],
    pub exports: &'ctx std::collections::BTreeMap<String, (usize, usize)>,
    pub symbols: &'ctx [(usize, usize)],
    pub dynamic_got: &'ctx std::collections::BTreeMap<(usize, usize), u32>,
    pub types: bald_wasm_types::types::TypeGroups,
    pub imports: &'ctx [(bald_wasm_object::object::Import<'a>, u32)],
    pub global_imports: &'ctx [bald_wasm_object::object::Import<'a>],
    pub tag_imports: &'ctx [(bald_wasm_object::object::Import<'a>, u32)],
    pub import_order: Option<&'ctx [(u8, u32)]>,
    pub tables: &'ctx bald_wasm_tables::tables::Tables<'a>,
    pub memory_type: bald_wasm_memory_policy::MemoryType,
    pub functions: &'ctx [(usize, usize)],
    pub weak_functions: &'ctx [bald_wasm_object::object::Stub],
    pub tls_type: u32,
    pub void_type: u32,
    pub wrappers: &'ctx [(u32, Vec<u8>)],
    pub live_tags: &'ctx std::collections::BTreeSet<(usize, usize)>,
}
fn row<'a>(import: &bald_wasm_object::object::Import<'a>, item: Item<'a>) -> Import<'a> {
    Import { module: import.module, name: import.name, item }
}

pub fn emit<'a>(input: Prefix<'a, 'a>) -> Result<(Vec<u8>, Vec<u8>)> {
    let Prefix {
        opts,
        inputs,
        data,
        function_layout,
        data_end,
        table_size,
        libraries,
        exports,
        symbols,
        dynamic_got,
        types,
        imports,
        global_imports,
        tag_imports,
        import_order,
        tables,
        memory_type,
        functions,
        weak_functions,
        tls_type,
        void_type,
        wrappers,
        live_tags,
    } = input;
    let objects = inputs.objects();
    let active = inputs.active();
    let type_maps = inputs.rows();
    let mut output = b"\0asm\x01\0\0\0".to_vec();
    let mut p = vec![];
    // Like wasm-ld, a non-PIC link that leaves symbols to the loader still
    // describes itself to it, with no relocatable memory of its own.
    if opts.pic() || opts.import_dynamic() || !libraries.is_empty() {
        // Threads agree through an atomic flag on who initializes the data.
        // wasm-ld forgets its alignment, so the flag traps if the loader
        // places a library that has only bytes at an odd address.
        let flag = opts.pic() && opts.shared_memory() && function_layout.initializer.is_some();
        let alignment = data
            .iter()
            .map(|&(oi, di)| objects[oi].data[di].alignment())
            .chain(
                objects
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| active[*i])
                    .flat_map(|(_, object)| object.symbols.iter())
                    .filter_map(|s| s.common().then_some(s.alignment)),
            )
            .chain(flag.then_some(2))
            .max()
            .unwrap_or(0);
        let (memory_size, table_entries) =
            if opts.pic() { (data_end, table_size) } else { (0, table_size.saturating_sub(opts.module.table_base)) };
        let memory_size = memory_size.try_into().context("dynamic memory exceeds dylink.0 size limit")?;
        name(&mut p, "dylink.0");
        dylink::sizes(&mut p, memory_size, alignment, table_entries.try_into()?);
        if !libraries.is_empty() {
            dylink::names(&mut p, 2, libraries.len() as u32, libraries.iter().map(|library| library.name.as_str()));
        }
        // LLVM's assembler marks other kinds of symbol TLS too; as in
        // wasm-ld, only exported data is listed.
        let tls = |s: &bald_wasm_object::object::Symbol| s.kind == 1 && s.flags & 0x100 != 0;
        let mut tls_exports: Vec<_> = exports.iter().filter(|(_, r)| tls(&objects[r.0].symbols[r.1])).collect();
        if !tls_exports.is_empty() {
            // As in wasm-ld: in export order, with the symbol's own flags.
            if tls_exports.len() > 1 {
                let symbol =
                    |r: &(usize, usize)| bald_wasm_wrap::wrap::output_name(opts, objects[r.0].symbols[r.1].name);
                let order = bald_wasm_image_sections::export_order::ExportOrder::new(
                    opts,
                    objects,
                    active,
                    Some(&mut tls_exports.iter().map(|&(_, r)| symbol(r))),
                );
                tls_exports.sort_by_cached_key(|&(_, r)| order.rank(symbol(r)));
            }
            let rows = tls_exports.iter().map(|(field, r)| (field.as_str(), objects[r.0].symbols[r.1].flags));
            dylink::exports(&mut p, tls_exports.len() as u32, rows);
        }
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
        for r in symbols.iter().chain(dynamic_got.keys()) {
            let sym = &objects[r.0].symbols[r.1];
            if !sym.weak()
                || !sym.undefined()
                || strongly_referenced(sym.name)
                || libraries.iter().any(|library| library.exports.contains_key(sym.name))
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
        if !weak.is_empty() {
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
            let rows = weak.iter().map(|&((module, field), (flags, _))| (module, field, flags));
            dylink::imports(&mut p, weak.len() as u32, rows);
        }
        if !opts.runtime_paths.is_empty() {
            let count = opts.runtime_paths.len().try_into()?;
            dylink::names(&mut p, 5, count, opts.runtime_paths.iter().map(String::as_str));
        }
        section(&mut output, 0, &p);
        p.clear();
    }
    // As in wasm-ld, a module without types or functions has neither section.
    if !types.groups().is_empty() {
        sections::types(&mut p, types.groups());
        section(&mut output, 1, &p);
    }
    if !imports.is_empty()
        || !global_imports.is_empty()
        || !tag_imports.is_empty()
        || !tables.imports.is_empty()
        || opts.memory_interface.imported()
    {
        p.clear();
        let count = imports.len() as u32
            + global_imports.len() as u32
            + tag_imports.len() as u32
            + u32::from(opts.memory_interface.imported())
            + tables.imports.len() as u32;
        // As in wasm-ld: the memory, then the table, the loader's bases,
        // the other imports and the GOT. Indices count each kind separately,
        // so the order of kinds is free.
        let memory = (opts.memory_interface.import()).map(|(module, name)| Import {
            module,
            name,
            item: Item::Memory(memory_type),
        });
        let table_rows = tables.imports.iter().map(|(import, ty)| row(import, Item::Table(ty)));
        let bases = global_imports
            .iter()
            .take_while(|import| {
                import.module == "env"
                    && matches!(
                        import.name,
                        "__stack_pointer" | "__init_stack_pointer" | "__memory_base" | "__table_base"
                    )
            })
            .count();
        let (bases, globals) = global_imports.split_at(bases);
        let global = |import: &bald_wasm_object::object::Import<'a>| row(import, Item::Global(import.ty));
        let function = |(import, ty): &(bald_wasm_object::object::Import<'a>, u32)| row(import, Item::Function(*ty));
        let tag = |(import, ty): &(bald_wasm_object::object::Import<'a>, u32)| row(import, Item::Tag(*ty));
        let ordered = import_order.into_iter().flatten().map(|&(kind, index)| {
            if kind == 0 { function(&imports[index as usize]) } else { tag(&tag_imports[index as usize]) }
        });
        let by_kind = import_order.is_none().then(|| imports.iter().map(function).chain(tag_imports.iter().map(tag)));
        let rows = (memory.into_iter())
            .chain(table_rows)
            .chain(bases.iter().map(global))
            .chain(ordered)
            .chain(by_kind.into_iter().flatten())
            .chain(globals.iter().map(global));
        sections::imports(&mut p, count, rows);
        section(&mut output, 2, &p);
    }
    // Always offer the constructor dispatcher. Like wasm-ld it is called by
    // startup code, not installed as a start section that could run it twice.
    if function_layout.function_count != 0 {
        p.clear();
        let own_type = |&(i, ci): &(usize, usize)| type_maps[i][objects[i].functions[ci] as usize];
        let (before, after) = functions.split_at(function_layout.signature_prefix);
        let rows = (function_layout.ctors_id.map(|_| void_type).into_iter())
            .chain(function_layout.tls_id.map(|_| tls_type))
            .chain(before.iter().map(own_type))
            .chain(weak_functions.iter().map(|stub| stub.ty))
            .chain((0..function_layout.runtime_void_count()).map(|_| void_type))
            .chain(after.iter().map(own_type))
            .chain(wrappers.iter().map(|(ty, _)| *ty));
        sections::indices(&mut p, function_layout.function_count, rows);
        section(&mut output, 3, &p);
    }
    if !tables.definitions.is_empty() {
        p.clear();
        sections::tables(&mut p, &tables.definitions);
        section(&mut output, 4, &p);
    }
    if !opts.memory_interface.imported() {
        p.clear();
        sections::memory(&mut p, memory_type);
        section(&mut output, 5, &p);
    }
    if !live_tags.is_empty() {
        p.clear();
        let rows = live_tags.iter().map(|&(oi, ti)| type_maps[oi][objects[oi].tags[ti] as usize]);
        sections::tags(&mut p, live_tags.len() as u32, rows);
        section(&mut output, 13, &p);
    }
    Ok((output, p))
}
