use crate::Options;
use anyhow::Result;
use bald_wasm_output::output::Linked;
use hashbrown::HashSet;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

pub struct Finish<'ctx, 'a> {
    pub function_layout: &'ctx bald_wasm_memory_types::FinalFunctions,
    pub inputs: bald_wasm_object::numbering::FinalInputs<'ctx, 'a>,
    pub archive_pool: Option<bald_wasm_inputs::inputs::ArchivePool>,
    /// The emitted data segments and their addresses.
    pub data: &'ctx [(usize, usize)],
    pub data_addrs: &'ctx bald_ragged_table::RaggedTable<Option<u64>>,
    pub features: BTreeSet<String>,
    pub native: bald_wasm_memory_types::NativeFunctions,
    pub global_imports: Vec<bald_wasm_object::object::Import<'a>>,
    pub got: BTreeMap<(usize, usize), u32>,
    pub imports: Vec<(bald_wasm_object::object::Import<'a>, u32)>,
    pub opts: &'ctx Options,
    pub output: Vec<u8>,
    pub output_data_count: u32,
    pub output_global_count: usize,
    pub output_segments: Vec<bald_wasm_segments::segments::Output<'a>>,
    pub passive_data: Vec<(usize, usize)>,
    pub staged: Option<bald_wasm_output::output::Staged>,
    pub symbols: Vec<(usize, usize)>,
    pub synthetic_global_ids: hashbrown::HashMap<bald_wasm_options::SyntheticGlobal, u32>,
    pub timer: &'ctx mut bald_timing::Timer,
    pub tls_base: u64,
    pub values: bald_wasm_values::values::SymbolValues,
    pub weak_functions: Vec<bald_wasm_object::object::Stub>,
    pub wrapper_ids: hashbrown::HashMap<(usize, usize), u32>,
}

pub fn finish(par: &bald_par::Par, input: Finish<'_, '_>) -> Result<Linked> {
    let Finish {
        function_layout,
        inputs,
        archive_pool,
        data,
        data_addrs,
        features,
        native,
        global_imports,
        got,
        imports,
        opts,
        mut output,
        output_data_count,
        output_global_count,
        output_segments,
        passive_data,
        staged,
        symbols,
        synthetic_global_ids,
        timer,
        tls_base,
        values,
        weak_functions,
        wrapper_ids,
    } = input;
    let functions = native.chunks();
    let function_ids = native.ids();
    let objects = inputs.objects();
    let active = inputs.active();
    let synthetic = [
        ("__wasm_call_ctors", function_layout.ctors_id),
        ("__wasm_init_memory", function_layout.init_memory_id()),
        ("__wasm_apply_data_relocs", function_layout.data_relocs_id),
        ("__wasm_apply_global_relocs", function_layout.global_relocs_id),
        ("__wasm_start", function_layout.start_id),
        ("__wasm_init_tls", function_layout.tls_id),
    ];
    let wrapper_name = |r: (usize, usize)| {
        format!("{}.command_export", bald_wasm_wrap::wrap::output_name(opts, objects[r.0].symbols[r.1].name))
    };
    if !opts.relocatable() && !opts.trace_symbols.is_empty() {
        for name in [Some("__wasm_call_ctors"), (!opts.pic()).then(|| opts.stack_pointer_name())].into_iter().flatten()
        {
            if opts.trace_symbols.contains(name) {
                opts.trace_line(format!("<internal>: definition of {name}"));
            }
        }
    }
    if opts.keep_metadata("name") {
        let (maps, literal) = {
            let mut literal = HashSet::new();
            let mut names = vec![None; imports.len() + function_layout.function_count as usize];
            // Like wasm-ld, an imported function is named after its symbol,
            // not after an explicit import name; the first symbol names an
            // import that several share.
            for r in &symbols {
                let sym = &objects[r.0].symbols[r.1];
                if sym.kind == 0
                    && sym.undefined()
                    && let Some(&index) = values.get(r)
                    && (index as usize) < imports.len()
                {
                    names[index as usize]
                        .get_or_insert(Cow::Borrowed(bald_wasm_wrap::wrap::output_name(opts, sym.name)));
                }
            }
            for (name, (import, _)) in names.iter_mut().zip(&imports) {
                name.get_or_insert(Cow::Borrowed(import.name));
            }
            let literal_functions = if let Some(pool) = archive_pool.as_deref().filter(|pool| {
                // After signature stubs come the linker's own functions, so
                // the inputs' indices are not contiguous.
                function_layout.signature_prefix == 0
                    && functions.len() >= 4096
                    && functions.is_sorted()
                    && pool.current_num_threads() > 1
                    && functions.first().zip(functions.last()).is_some_and(|(a, b)| a.0 != b.0)
            }) {
                crate::function_names::collect(
                    par,
                    &mut names,
                    function_ids[functions[0].0][functions[0].1].expect("missing function index") as usize,
                    objects,
                    function_ids,
                    functions,
                    opts.diagnostics.demangle,
                    pool,
                )
            } else {
                crate::function_names::collect_serial(
                    &mut names,
                    objects,
                    function_ids,
                    functions,
                    opts.diagnostics.demangle,
                )
            };
            literal.extend(literal_functions.into_iter().map(|index| (1, index)));
            // --wrap gives the original definition the wrapper's symbol name
            // and a `__real_` alias; wasm-ld still names that body after the
            // wrapped symbol.
            if !opts.wrap.is_empty() {
                for (oi, object) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
                    for s in &object.symbols {
                        if s.kind == 0
                            && !s.undefined()
                            && let Some(name) = s.name.strip_prefix("__real_").filter(|name| opts.wrap.contains(name))
                            && let Some(index) = (s.index as usize)
                                .checked_sub(object.imports.len())
                                .and_then(|ci| function_ids[oi].get(ci).copied().flatten())
                            && !literal.contains(&(1, index))
                            && names[index as usize]
                                .as_deref()
                                .is_some_and(|old| old.strip_prefix("__wrap_") == Some(name))
                        {
                            names[index as usize] = Some(Cow::Borrowed(name));
                        }
                    }
                }
            }
            // wasm-ld shows the `main` that takes arguments as `main`, even
            // without --demangle.
            for name in names.iter_mut().flatten() {
                if name == crate::metadata::MAIN_ARGC_ARGV {
                    *name = Cow::Borrowed("main");
                } else if name.strip_prefix("signature_mismatch:") == Some(crate::metadata::MAIN_ARGC_ARGV) {
                    *name = Cow::Borrowed("signature_mismatch:main");
                }
            }
            // wasm-ld names the stub of an ignored strong reference
            // undefined_stub, not after the symbol (it shares one per
            // signature).
            for (index, stub) in weak_functions.iter().enumerate() {
                let symbol = &objects[stub.symbol.0].symbols[stub.symbol.1];
                names[function_layout.weak_start as usize + index] = Some(if stub.weak {
                    // Named, like the symbol, `main` for `__main_argc_argv`.
                    let name = if symbol.name == crate::metadata::MAIN_ARGC_ARGV { "main" } else { symbol.name };
                    format!("undefined_weak:{name}").into()
                } else {
                    Cow::Borrowed("undefined_stub")
                });
            }
            for (name, index) in synthetic {
                if let Some(index) = index {
                    names[index as usize] = Some(name.into());
                }
            }
            for (&r, &index) in &wrapper_ids {
                names[index as usize] = Some(wrapper_name(r).into());
            }
            let mut global_names = vec![None; output_global_count];
            for (i, g) in global_imports.iter().enumerate() {
                global_names[i] = Some(g.name.into());
            }
            for (global, &index) in &synthetic_global_ids {
                global_names[global_imports.len() + index as usize] = Some(global.name().into());
            }
            for &r in &symbols {
                let sym = &objects[r.0].symbols[r.1];
                if sym.kind == 2 {
                    let slot = &mut global_names[values[&r] as usize];
                    if let Some(debug) = objects[r.0].debug_names.get(&(7, sym.index)) {
                        *slot = Some((*debug).into());
                        if opts.diagnostics.demangle {
                            literal.insert((7, values[&r] as u32));
                        }
                    } else {
                        *slot = Some(sym.name.into());
                    }
                }
            }
            for (&r, &index) in &got {
                let sym = &objects[r.0].symbols[r.1];
                global_names[index as usize].get_or_insert_with(|| {
                    let weak_stub = sym.kind == 0
                        && sym.undefined()
                        && sym.weak()
                        && values
                            .get(&r)
                            .and_then(|value| value.checked_sub(u64::from(function_layout.weak_start)))
                            .and_then(|index| usize::try_from(index).ok())
                            .and_then(|index| weak_functions.get(index))
                            .is_some_and(|stub| stub.weak);
                    format!(
                        "GOT.{}.internal.{}{}",
                        if sym.kind == 0 { "func" } else { "data" },
                        if weak_stub { "undefined_weak:" } else { "" },
                        crate::metadata::display_name(sym.name, opts.diagnostics.demangle)
                    )
                    .into()
                });
            }
            let mut data_names = vec![None; output_data_count as usize];
            for (index, &(oi, di)) in passive_data.iter().enumerate() {
                data_names[index] = Some(objects[oi].data_names[di].into());
            }
            if opts.pic() && !opts.shared_memory() {
                // Cooperative threading's TLS templates follow the combined
                // data, which is there when anything else is stored.
                let templates = opts.cooperative_threading();
                // As in the image, none when __wasm_init_memory clears all
                // the data there is.
                let combined =
                    (output_segments.iter()).any(|s| s.runtime.index.is_some() && !(templates && s.runtime.tls));
                if combined {
                    data_names[passive_data.len()] =
                        Some(crate::segments::combined_name(&output_segments, templates).into());
                }
                for segment in output_segments.iter().filter(|s| templates && s.runtime.tls) {
                    if let Some(index) = segment.runtime.index {
                        data_names[index as usize] = Some(segment.name.as_str().into());
                    }
                }
            } else {
                for segment in &output_segments {
                    if let Some(index) = segment.runtime.index {
                        data_names[index as usize] = Some(segment.name.as_str().into());
                    }
                }
            }
            // wasm-ld names no tables.
            let maps = [(1, names), (7, global_names), (9, data_names)];
            (maps, literal)
        };
        crate::metadata::names(par, &mut output, opts, &maps, &literal, archive_pool.as_deref());
    }
    timer.phase("wasm-names");
    crate::metadata::append(&mut output, objects, active, features, opts);
    if opts.print_map || opts.map.is_some() {
        let segment_index = crate::segments::AddressIndex::new(&output_segments);
        // A symbol at its input segment's end lies outside the output segment
        // that lists it, or in the next one, so find that from the input's own
        // start. Pooled strings and empty segments have only the value.
        let output_segment = |oi: usize, di: usize, value: u64| {
            let start = data_addrs[oi].get(di).copied().flatten();
            start
                .and_then(|start| segment_index.containing(start))
                .filter(|&i| {
                    let runtime = &output_segments[i].runtime;
                    runtime.address <= value && value - runtime.address <= u64::from(runtime.size)
                })
                .or_else(|| segment_index.containing_or_end(value))
                .map(|i| &output_segments[i])
        };
        let data_location = |value: u64, segment: Option<&crate::segments::Output>| {
            let template = segment.is_some_and(|o| opts.cooperative_threading() && o.runtime.tls);
            let (index, offset) = if opts.pic() && !opts.shared_memory() && !template {
                (segment.filter(|s| s.runtime.index.is_some()).map(|_| passive_data.len() as u32), value)
            } else {
                (segment.and_then(|o| o.runtime.index), segment.map_or(0, |o| value - o.runtime.address))
            };
            crate::reports::Location::Data { segment: index, offset, address: value }
        };
        let mut unnamed: HashSet<(usize, usize)> = data.iter().copied().collect();
        let mut rows: Vec<_> = objects
            .iter()
            .enumerate()
            .filter(|(oi, _)| active[*oi])
            .flat_map(|(oi, object)| (0..object.symbols.len()).map(move |si| (oi, si)))
            .filter_map(|r| {
                let s = &objects[r.0].symbols[r.1];
                // Undefined data has no input storage, including weak zero
                // values. Only its defining object's map row owns storage.
                // Likewise a reference to a linker-made function, such as
                // __wasm_call_ctors, does not own its body.
                if !matches!(s.kind, 0..=2)
                    || (s.kind != 2 && s.undefined())
                    || objects[r.0].name.starts_with("<linker-")
                {
                    return None;
                }
                let value = values.get(&r).copied().or_else(|| {
                    (s.kind == 0 && !s.undefined())
                        .then(|| {
                            (s.index as usize)
                                .checked_sub(objects[r.0].imports.len())
                                .and_then(|ci| function_ids[r.0].get(ci).copied().flatten())
                                .map(u64::from)
                        })
                        .flatten()
                })?;
                let mut output = ".bss";
                let location = if s.kind == 0 {
                    crate::reports::Location::Function(value as u32)
                } else if s.kind == 1 {
                    unnamed.remove(&(r.0, s.index as usize));
                    let segment = output_segment(r.0, s.index as usize, value);
                    output = segment.map_or(output, |segment| segment.name.as_str());
                    data_location(value, segment)
                } else {
                    crate::reports::Location::Index(value)
                };
                let mut row = crate::reports::MapSymbol::new(&objects[r.0], r.1, location, || output);
                if s.kind == 1 && s.flags & 0x100 != 0 {
                    row.tls_offset = Some(value.wrapping_sub(tls_base));
                }
                if let Some(name) = row.name.strip_prefix("signature_mismatch:") {
                    row.source = "<internal>".into();
                    row.input = name.to_owned();
                    row.name = name.to_owned();
                }
                Some(row)
            })
            .collect();
        rows.extend(data.iter().filter(|r| unnamed.contains(*r)).filter_map(|&(oi, di)| {
            let address = data_addrs[oi][di]?;
            let segment = output_segment(oi, di, address);
            let output = segment.map_or(".bss", |segment| segment.name.as_str());
            Some(crate::reports::MapSymbol::segment(&objects[oi], di, data_location(address, segment), output))
        }));
        let mut internal = |name: String, index| {
            rows.push(crate::reports::MapSymbol::internal(name, crate::reports::Location::Function(index)))
        };
        for (name, index) in synthetic {
            if let Some(index) = index {
                internal(name.into(), index);
            }
        }
        for (i, stub) in weak_functions.iter().enumerate() {
            let name = if stub.weak {
                objects[stub.symbol.0].symbols[stub.symbol.1].name.to_owned()
            } else {
                "undefined_stub".into()
            };
            internal(name, function_layout.weak_start + i as u32);
        }
        for (&r, &index) in &wrapper_ids {
            internal(wrapper_name(r), index);
        }
        for (global, &index) in &synthetic_global_ids {
            rows.push(crate::reports::MapSymbol::internal(
                global.name().into(),
                crate::reports::Location::Index(global_imports.len() as u64 + u64::from(index)),
            ));
        }
        crate::reports::map(par, opts, &output, imports.len() as u32, global_imports.len() as u32, rows)?;
    }
    use bald_wasm_output::output::Image;
    let image = match staged {
        None => Image::Full(output),
        Some(prefix) => Image::Staged { prefix, remaining: output },
    };
    Ok(Linked { image, placed: None, facts: Default::default(), data_end: 0, room_limit: 0, workers: archive_pool })
}
