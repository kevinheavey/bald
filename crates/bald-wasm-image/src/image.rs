use anyhow::{Context, Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_binary::binary::RelocEncoding;
use bald_wasm_binary::binary::{blob, name, section, uint, uint_len};
use bald_wasm_image_layout::layout::Image;
use bald_wasm_object::object::{Reloc, TRAP_BODY};
use bald_wasm_output::output::Linked;
use bald_wasm_resolution::link::{function_type_index, symbol_ref};
use std::borrow::Cow;

/// A snapshot addresses bodies by CODE ordinal, excluding imported functions.
/// Only the constructor can turn a finalized function index into an ordinal.
struct BodyOrdinals(std::collections::HashMap<Ref, u32>);
impl BodyOrdinals {
    fn new(functions: &[Ref], imported: usize, index: impl Fn(Ref) -> Option<u32>) -> Result<Self> {
        let imported = u32::try_from(imported)?;
        // Synthetic bodies can be interleaved with native ones.
        let mut bodies = std::collections::HashMap::with_capacity(functions.len());
        for &chunk in functions {
            let id = index(chunk).context("retained function has no output index")?;
            let ordinal = id.checked_sub(imported).context("native function precedes imports")?;
            bodies.insert(chunk, ordinal);
        }
        Ok(Self(bodies))
    }
}

pub fn image(
    par: &bald_par::Par,
    input: Image<'_, '_>,
    provisional: bald_wasm_memory_types::ProvisionalFunctions,
) -> Result<Linked> {
    let (
        input,
        bald_wasm_image_layout::layout::Layout {
            signature_stub_ids,
            mut table_functions,
            pinned_slots,
            got,
            local_got_count: _,
            table_size,
            import_table: _,
            mut tables,
            table_ids,
            functions: ref function_layout,
            mut wrappers,
            wrapper_ids,
            synthetic_wrapper_ids,
            mut code_offsets,
            mut code_offset,
            custom_strings,
            custom_offsets,
            custom_sizes: _,
        },
    ) = bald_wasm_image_layout::layout::prepare(input, provisional)?;
    let init_memory_id = function_layout.init_memory_id();
    let Image {
        memory,
        mut constructors,
        dtors: _,
        dynamic_got,
        exports,
        features,
        libraries,
        mut numbering,
        opts,
        pointer_type,
        runtime_exports,
        signature_stubs: _,
        synthetic_global_ids,
        table64,
        timer,
        mut tls_type,
        mut types,
        mut void_type,
        want_ctors,
    } = input;
    let objects = numbering.objects();
    let active = numbering.active();
    let bald_wasm_memory_types::MemoryState {
        resolved:
            bald_wasm_memory_types::ResolvedInputs {
                address_limit,
                archive_pool,
                defs,
                mut global_imports,
                mut imports,
                live_tags,
                resolution_cache,
                symbols,
                synthetic_globals,
                synthetic_object,
                mut tag_imports,
                values,
                mut weak_functions,
                stub_aliases: _,
            },
        commons,
        data,
        data_addrs,
        data_end,
        element_ids,
        native,
        init_flag: _,
        memory_type,
        live_globals,
        passive_data,
        passive_elements,
        passive_ids,
        retained_dwarf: _,
        stack_top,
        strings,
        tls: tls_layout,
    } = memory;
    let functions = native.chunks();
    let function_ids = native.ids();
    let (tls_base, tls_size) = tls_layout.bounds();
    let memory64 = memory_type.memory64();
    // As in wasm-ld, live TLS needs atomics and bulk-memory, with or
    // without shared memory; cooperative threading needs no atomics.
    if opts.diagnostics.check_features && tls_layout.present() {
        let missing: Vec<_> = ["bulk-memory", "atomics"]
            .into_iter()
            .filter(|&feature| !(opts.cooperative_threading() && feature == "atomics"))
            .filter(|feature| !features.contains(*feature))
            .map(|feature| format!("'{feature}' feature must be used in order to use thread-local storage"))
            .collect();
        ensure!(missing.is_empty(), "{}", missing.join("\n"));
    }
    let import_order = bald_wasm_import_names::type_import_order::interleave(
        opts,
        objects,
        active,
        &symbols,
        &imports,
        &tag_imports,
        |r| values.get(&r).copied(),
    );
    bald_wasm_used_types::retain(
        &mut numbering,
        bald_wasm_used_types::Uses {
            function_layout,
            opts,
            functions,
            live_tags: &live_tags,
            live_globals: &live_globals,
            global_imports: &mut global_imports,
            tables: &mut tables,
            types: &mut types,
            imports: &mut imports,
            tag_imports: &mut tag_imports,
            import_order: import_order.as_deref(),
            stubs: &mut weak_functions,
            wrappers: &mut wrappers,
            tls_type: &mut tls_type,
            void_type: &mut void_type,
        },
    )?;
    let resolution_cache = resolution_cache.freeze();
    let startup_tls_base = opts.startup_tls_base(&synthetic_globals);
    // PIC imports __memory_base, __table_base and a used __stack_pointer
    // from env; other links define the linker's globals after the imports.
    let synthetic_global_indices: hashbrown::HashMap<String, u64> = (global_imports.iter())
        .enumerate()
        .filter(|(_, import)| import.module == "env")
        .map(|(index, import)| (import.name.to_owned(), index as u64))
        .chain(
            (synthetic_global_ids.iter())
                .map(|(global, &id)| (global.name().to_owned(), global_imports.len() as u64 + u64::from(id))),
        )
        .collect();
    let (memory_base, table_base) = if opts.pic() {
        (synthetic_global_indices["__memory_base"] as u32, synthetic_global_indices["__table_base"] as u32)
    } else {
        (0, 1)
    };
    let call_imports = if opts.shared() {
        bald_wasm_import_names::weak_call_indices(opts, objects, &symbols, &imports)
    } else {
        hashbrown::HashMap::new()
    };
    if !call_imports.is_empty() {
        // Only slots the weak symbols alone asked for follow the loader.
        let indices: hashbrown::HashMap<_, _> = (call_imports.iter())
            .map(|(r, &index)| (values[r], u64::from(index)))
            .filter(|(body, _)| !pinned_slots.contains(body))
            .collect();
        for function in &mut table_functions {
            if let Some(&index) = indices.get(function) {
                *function = index;
            }
        }
    }
    let patcher = bald_wasm_patch::Patcher {
        call_imports: &call_imports,
        opts,
        inputs: numbering.view(),
        custom_offsets: &custom_offsets,
        values: &values,
        dynamic_got: &dynamic_got,
        got: &got,
        table_ids: &table_ids,
        custom_strings: &custom_strings,
        strings: &strings,
        address_limit,
        tls_base,
        // As in wasm-ld, PIC output without shared memory locates TLS
        // variables relative to __memory_base in debug info.
        tls_debug: (opts.multithreaded() || !opts.pic()) && data.iter().any(|&(oi, di)| objects[oi].data[di].tls),
        data_addrs: &data_addrs,
        function_ids,
        defs: &defs,
        resolution_cache: &resolution_cache,
        weak_start: function_layout.weak_start,
        weak_end: function_layout.weak_start + weak_functions.len() as u32,
        signature_stub_ids: &signature_stub_ids,
        synthetic_global_indices: &synthetic_global_indices,
    };
    let resolve = |r| patcher.resolve(r);
    // The roots of what keeps each import live, for a re-placing patch.
    // A member's own exports do not select it; only --export does, as -u.
    let witness_exports: std::collections::BTreeMap<_, _> = match opts.record_patch {
        true => (exports.iter())
            .filter(|(name, r)| !objects[r.0].lazy || opts.exports.contains(*name))
            .map(|(name, &r)| (name.clone(), r))
            .collect(),
        false => Default::default(),
    };
    let mut compressed_bodies = Vec::new();
    if opts.sections.compressed() {
        let mut position = uint_len(function_layout.function_count) as u32;
        let mut locations =
            bald_wasm_compress::compress::locations::Locations::new(objects.iter().map(|object| object.code.len()));
        for &(oi, ci) in functions {
            let source = patcher.code(oi, ci);
            let chunk = source.chunk();
            ensure!(
                !objects[oi].relocs(chunk).iter().any(|r| matches!(r.kind, 8 | 22)),
                "function-offset relocation in compressed code is unsupported"
            );
            let patched = source.patch(&code_offsets)?;
            let (bytes, mut location) = bald_wasm_segments::segments::rewrite_code::<true>(
                &objects[oi],
                ci,
                &patched,
                |di| passive_ids[&(oi, di)],
                |ei| element_ids[&(oi, ei)],
            )?;
            let size = u32::try_from(bytes.len())?;
            position = position.checked_add(uint_len(size) as u32).context("code section overflow")?;
            location.start = position;
            locations.insert((oi, ci), location);
            position = position.checked_add(size).context("code section overflow")?;
            compressed_bodies.push(bytes.into_owned());
        }
        code_offsets = locations;
    }
    timer.phase("wasm-compress");
    let (mut output, mut p) = bald_wasm_image_prefix::emit(bald_wasm_image_prefix::Prefix {
        function_layout,
        opts,
        inputs: patcher.inputs,
        data: &data,
        data_end,
        table_size,
        libraries: &libraries,
        exports: &exports,
        symbols: &symbols,
        dynamic_got: &dynamic_got,
        types,
        imports: &imports,
        global_imports: &global_imports,
        tag_imports: &tag_imports,
        import_order: import_order.as_deref(),
        tables: &tables,
        memory_type,
        functions,
        weak_functions: &weak_functions,
        tls_type,
        void_type,
        wrappers: &wrappers,
        live_tags: &live_tags,
    })?;
    let (output_global_count, abi_exports) = bald_wasm_image_sections::emit(bald_wasm_image_sections::Input {
        function_layout,
        features: &features,
        synthetic_globals,
        stack_top,
        memory64,
        pointer_type,
        tls_base,
        tls_size,
        tls_alignment: tls_layout.alignment(),
        live_globals: &live_globals,
        code_offsets: &code_offsets,
        data: &data,
        exports,
        wrapper_ids: &wrapper_ids,
        synthetic_wrapper_ids: &synthetic_wrapper_ids,
        global_imports: &global_imports,
        want_ctors,
        runtime_exports,
        synthetic_global_ids: &synthetic_global_ids,
        tables: &tables,
        table_functions,
        passive_elements: &passive_elements,
        table64,
        imports: &imports,
        patcher: &patcher,
        output: &mut output,
        p: &mut p,
    })?;
    let target_address = |r: Ref, addend: i64| -> Result<_> {
        let symbol = &objects[r.0].symbols[r.1];
        use bald_wasm_shared::shared::Address;
        // A GOT entry already holds the symbol's address. No string-pool
        // mapping or direct address computation applies to the addend.
        if let Some(&global) = dynamic_got.get(&r) {
            return Ok(Address::GotPlus { global, offset: (addend as u64) & address_limit });
        }
        let (global, value) = if symbol.kind == 0 {
            // A missing weak function's null address is absolute, even with
            // a nonzero loader table base.
            match values.get(&r) {
                Some(&value) => patcher.direct_function(r, value)?.relative(table_base),
                // An address-only weak reference has no stub at all.
                _ => (None, 0),
            }
        } else {
            // Undefined data not imported (hidden weak) is at address zero,
            // not relative to __memory_base.
            (
                ((!symbol.absolute() && !symbol.undefined()) || r.0 == synthetic_object).then_some(memory_base),
                values[&r],
            )
        };
        let mut offset = value.wrapping_add(addend as u64);
        if symbol.kind == 1 && !symbol.undefined() && !symbol.common() && !symbol.absolute() {
            offset = strings.symbol_address(r.0, symbol).map_or(offset, |address| address.wrapping_add(addend as u64));
        }
        let offset = offset & address_limit;
        Ok(match global {
            None => Address::Absolute(offset),
            Some(global) => Address::BasePlus { global, offset },
        })
    };
    // Ordinary data acquired addresses monotonically in layout order. Pooled
    // strings and common symbols are appended separately and still need sorting.
    let mut pending_segments =
        bald_wasm_segments::segments::Pending::new(strings.pools().is_empty() && commons.is_empty());
    let zeroed = (!opts.pic() || opts.pie()) && !opts.memory_interface.imported();
    // As in wasm-ld, only BSS is left out of the data section: TLS zeros
    // stay in the one TLS segment that each thread's block copies.
    let zero_fill = !opts.emit_relocs && (init_memory_id.is_some() || zeroed);
    let mut function_offsets = bald_wasm_patch::FunctionOffsets::new();
    let names = bald_wasm_segments::segments::Names::new(opts, objects)?;
    // Pooled strings are emitted once per pool. Resolve ordinary addresses
    // only for direct chunks and stores that actually survive filtering.
    let address = |oi: usize, di: usize| data_addrs[oi][di].context("missing data address");
    let direct = data
        .iter()
        .copied()
        .filter(|&(oi, di)| !objects[oi].data_strings[di] || strings.pool((oi, di)).is_none())
        .map(|(oi, di)| address(oi, di).map(|start| (oi, di, start)));
    for chunk in direct {
        let (oi, di, start) = chunk?;
        let d = &objects[oi].data[di];
        let name = names.get(objects, (oi, di));
        let previous_offsets = function_offsets.len();
        pending_segments.push((
            name,
            start,
            if d.relocs.is_empty() {
                Cow::Borrowed(d.bytes)
            } else {
                Cow::Owned(patcher.patch_data(oi, di, &code_offsets, &mut function_offsets)?)
            },
            d.tls,
            // A function-relative initializer may become nonzero once the
            // synthetic CODE prefix is added; retain its storage until then.
            name.starts_with(".bss") && zero_fill && function_offsets.len() == previous_offsets,
        ));
    }
    for &(address, size) in commons.values() {
        pending_segments.push((".bss", address, Cow::Owned(vec![0; usize::try_from(size)?]), false, zero_fill));
    }
    for pool in strings.pools() {
        pending_segments.push((
            pool.name.as_str(),
            pool.base.unwrap(),
            Cow::Borrowed(pool.bytes.as_slice()),
            false,
            false,
        ));
    }
    let mut output_segments = pending_segments.finish()?;
    let mut data_count = passive_data.len() as u32;
    for segment in &mut output_segments {
        if segment.runtime.index.is_some() {
            segment.runtime.index = Some(data_count);
            data_count += 1;
        }
    }
    // PIC output combines its active data into one segment at
    // __memory_base; with cooperative threading the TLS templates follow
    // it, passive, as in wasm-ld.
    let pic_templates = opts.pic() && opts.cooperative_threading();
    // As in wasm-ld, there is none when __wasm_init_memory clears all the
    // data there is.
    let combined_data =
        output_segments.iter().any(|s| s.runtime.index.is_some() && !(pic_templates && s.runtime.tls));
    if pic_templates {
        let mut next = passive_data.len() as u32 + u32::from(combined_data);
        for segment in output_segments.iter_mut().filter(|s| s.runtime.tls) {
            if segment.runtime.index.is_some() {
                segment.runtime.index = Some(next);
                next += 1;
            }
        }
    }
    let segments: Vec<_> = output_segments.iter().map(|s| s.runtime.clone()).collect();
    let tls_got: Vec<_> = got
        .iter()
        .filter(|(r, _)| {
            opts.multithreaded()
                && !dynamic_got.contains_key(r)
                && !objects[r.0].symbols[r.1].undefined()
                && objects[r.0].symbols[r.1].flags & 0x100 != 0
        })
        .map(|(&r, &index)| (index, values[&r] - tls_base))
        .collect();
    // Only fixed-width table and memory addresses need dynamic stores.
    // In particular an indirect call's type index never names a symbol.
    let store_target = |oi, rel: &Reloc| {
        if !matches!(rel.kind, 2 | 5 | 16 | 19) {
            return None;
        }
        rel.symbol_index().map(|index| resolve(symbol_ref(oi, index)))
    };
    let mut tls_stores = Vec::new();
    if opts.pic() || opts.import_dynamic() || !libraries.is_empty() {
        for &(oi, di) in &data {
            if !objects[oi].data[di].tls {
                continue;
            }
            for rel in objects[oi].relocs(&objects[oi].data[di]) {
                if let Some(target) = store_target(oi, &rel)
                    && (opts.pic() || dynamic_got.contains_key(&target))
                {
                    ensure!(
                        rel.encoding() == if memory64 { RelocEncoding::Fixed64 } else { RelocEncoding::Fixed32 },
                        "dynamic data relocation width does not match memory width"
                    );
                    tls_stores
                        .push((address(oi, di)? - tls_base + rel.offset as u64, target_address(target, rel.addend)?));
                }
            }
        }
    }
    // With cooperative threading, the TLS base is set through
    // __wasm_set_tls_base: an import, or an input's definition.
    let set_tls_base = if opts.cooperative_threading() {
        let name = "__wasm_set_tls_base";
        Some(
            imports
                .iter()
                .position(|(import, _)| import.module == "env" && import.name == name)
                .map(|index| index as u32)
                .or_else(|| (defs.get(name).and_then(|r| values.get(r))).map(|&value| value as u32))
                .context("missing cooperative TLS base setter")?,
        )
    } else {
        None
    };
    let tls = bald_wasm_runtime::runtime::Tls {
        base: tls_base,
        size: tls_size,
        set: set_tls_base,
        global: global_imports.len() as u32 + synthetic_global_ids.get(&opts.tls_base()).copied().unwrap_or(0),
        got: &tls_got,
        stores: &tls_stores,
    };
    let output_data_count = if opts.pic() && !opts.shared_memory() {
        passive_data.len() as u32
            + u32::from(combined_data)
            + if pic_templates {
                (output_segments.iter()).filter(|s| s.runtime.tls && s.runtime.index.is_some()).count() as u32
            } else {
                0
            }
    } else {
        data_count
    };
    // As in wasm-ld, threads need the data count for their TLS templates;
    // without data segments there is no count section.
    if output_data_count != 0 && (opts.shared_memory() || !passive_data.is_empty() || opts.cooperative_threading()) {
        p.clear();
        uint(&mut p, output_data_count);
        section(&mut output, 12, &p);
    }
    // Linker functions precede native code; command wrappers follow it.
    // Build their small prefix before reserving the native body span.
    // Constructors run in priority order, input order within one.
    constructors.sort_by_key(|(priority, _)| *priority);
    let code_tail = (|| -> Result<(Vec<u8>, usize)> {
        let mut tail = Vec::new();
        if function_layout.ctors_id.is_some() {
            let mut body = vec![0];
            for &(_, r) in &constructors {
                body.push(0x10);
                // A side module calls a preemptible weak constructor through
                // its import, like any other call, so the loader's winner runs.
                let index = call_imports.get(&r).map(|&i| u64::from(i)).or_else(|| values.get(&r).copied());
                let index = index
                    .with_context(|| format!("constructor {} has no function index", objects[r.0].symbols[r.1].name))?;
                uint(&mut body, index.try_into()?);
                // Like wasm-ld, drop whatever a constructor returns.
                let ty = objects[r.0].type_info.function(function_type_index(objects, r)?)?;
                body.extend(ty.results().iter().map(|_| 0x1a));
            }
            body.push(0x0b);
            blob(&mut tail, &body);
        }
        if function_layout.tls_id.is_some() {
            blob(&mut tail, &bald_wasm_runtime::runtime::init_tls(&segments, &tls, memory64)?);
        }
        let middle_start = tail.len();
        for _ in &weak_functions {
            blob(&mut tail, TRAP_BODY);
        }
        let append_memory_init = |tail: &mut Vec<u8>| -> Result<()> {
            use bald_wasm_memory_types::Initialization;
            let base = opts.pic().then_some(memory_base);
            let Some(init) = function_layout.initializer else {
                return Ok(());
            };
            let body = match init.action {
                Initialization::Shared { flag } if opts.emit_relocs => {
                    // --emit-relocs writes BSS into the data section, but as
                    // in wasm-ld it is still zero-filled rather than copied
                    // and dropped.
                    let segments: Vec<_> = (output_segments.iter())
                        .map(|s| {
                            let bss = !s.runtime.tls && s.name.starts_with(".bss");
                            bald_wasm_runtime::runtime::Segment {
                                index: s.runtime.index.filter(|_| !bss),
                                ..s.runtime.clone()
                            }
                        })
                        .collect();
                    bald_wasm_runtime::runtime::init_memory(&segments, flag, &tls, memory64, base)
                }
                Initialization::Shared { flag } => {
                    bald_wasm_runtime::runtime::init_memory(&segments, flag, &tls, memory64, base)
                }
                Initialization::Cooperative { clear_bss } => bald_wasm_runtime::runtime::init_memory_cooperative(
                    &segments,
                    tls.cooperative().context("missing cooperative TLS recipe")?,
                    clear_bss,
                    memory64,
                    base,
                ),
                Initialization::ImportedBss => bald_wasm_runtime::runtime::init_bss(&segments, memory64, base),
            }?;
            blob(tail, &body);
            Ok(())
        };
        if opts.pic() {
            // Without shared memory the TLS block is ordinary module data:
            // __tls_base and TLS GOT entries are __memory_base-relative.
            let tls_base = bald_wasm_shared::shared::Address::BasePlus { global: memory_base, offset: tls_base };
            let mut initializers: Vec<_> = startup_tls_base.then_some((tls.global, tls_base)).into_iter().collect();
            let internal = initializers.len();
            // As in wasm-ld, a stub function's entry is a constant null.
            for (&r, &index) in &got {
                if !dynamic_got.contains_key(&r)
                    && !(objects[r.0].symbols[r.1].kind == 0 && values.get(&r).is_some_and(|&v| patcher.is_stub(v)))
                    && (!opts.multithreaded() || objects[r.0].symbols[r.1].flags & 0x100 == 0)
                {
                    initializers.push((index, target_address(r, 0)?));
                }
            }
            // As in wasm-ld, internal GOT entries are set in global order.
            initializers[internal..].sort_unstable_by_key(|&(index, _)| index);
            initializers.dedup_by_key(|&mut (index, _)| index);
            let mut stores = vec![];
            for &(oi, di) in &data {
                let d = &objects[oi].data[di];
                for rel in objects[oi].relocs(d) {
                    if !(opts.multithreaded() && d.tls)
                        && let Some(target) = store_target(oi, &rel)
                    {
                        ensure!(
                            rel.encoding() == if memory64 { RelocEncoding::Fixed64 } else { RelocEncoding::Fixed32 },
                            "dynamic data relocation width does not match memory width"
                        );
                        stores.push((address(oi, di)? + rel.offset as u64, target_address(target, rel.addend)?));
                    }
                }
            }
            if function_layout.data_relocs_id.is_some() {
                blob(
                    &mut tail,
                    &bald_wasm_shared::shared::apply_relocations(&[], &stores, Some(memory_base), memory64)?,
                );
            }
            append_memory_init(&mut tail)?;
            if let Some(global_relocs_id) = function_layout.global_relocs_id {
                blob(
                    &mut tail,
                    &bald_wasm_shared::shared::apply_relocations(&initializers, &[], Some(memory_base), memory64)?,
                );
                // As in wasm-ld, __wasm_start applies the global relocations,
                // then initializes memory.
                if let Some(init_memory_id) = init_memory_id {
                    blob(&mut tail, &bald_wasm_runtime::runtime::start(&[global_relocs_id, init_memory_id]));
                }
            }
        } else {
            if function_layout.data_relocs_id.is_some() {
                // Dynamic imports in non-PIC output: like wasm-ld, store the
                // imported data and function addresses that the patcher left
                // zero.
                let mut stores = vec![];
                for &(oi, di) in &data {
                    let d = &objects[oi].data[di];
                    for rel in objects[oi].relocs(d) {
                        if !(opts.multithreaded() && d.tls)
                            && let Some(target) = store_target(oi, &rel)
                            && dynamic_got.contains_key(&target)
                        {
                            ensure!(
                                rel.encoding()
                                    == if memory64 { RelocEncoding::Fixed64 } else { RelocEncoding::Fixed32 },
                                "dynamic data relocation width does not match memory width"
                            );
                            stores.push((address(oi, di)? + rel.offset as u64, target_address(target, rel.addend)?));
                        }
                    }
                }
                blob(&mut tail, &bald_wasm_shared::shared::apply_relocations(&[], &stores, None, memory64)?);
            }
            append_memory_init(&mut tail)?;
        }
        Ok((tail, middle_start))
    })();
    let (mut code_prefix, middle_start) = code_tail?;
    let code_middle = code_prefix.split_off(middle_start);
    let prefix_len = u32::try_from(code_prefix.len() + code_middle.len()).context("code section overflow")?;
    let signature_prefix = function_layout.signature_prefix;
    code_offsets.shift(&functions[..signature_prefix], code_prefix.len().try_into()?)?;
    code_offsets.shift(&functions[signature_prefix..], prefix_len)?;
    code_offset = code_offset.checked_add(prefix_len).context("code section overflow")?;
    crate::offsets::refresh(&mut output_segments, &patcher, &code_offsets, function_offsets)?;
    let mut code_tail = Vec::new();
    for (_, body) in wrappers {
        blob(&mut code_tail, &body);
    }
    bald_wasm_image_code::emit(
        par,
        bald_wasm_image_code::Input {
            code_prefix: &code_prefix,
            code_middle: &code_middle,
            signature_prefix,
            code_offset,
            function_count: function_layout.function_count,
            functions,
            code_offsets: &code_offsets,
            passive_ids: &passive_ids,
            element_ids: &element_ids,
            archive_pool: &archive_pool,
            passive_data: &passive_data,
            patcher: &patcher,
            output: &mut output,
            p: &mut p,
            code_tail: Ok(code_tail),
            compressed_bodies: &compressed_bodies,
            output_data_count,
            output_segments: &output_segments,
        },
    )?;
    let mut staged = None;
    if !opts.pic() || opts.shared_memory() {
        let segments = passive_data.iter().map(|&(oi, di)| (None, objects[oi].data[di].bytes)).chain(
            output_segments.iter().filter_map(|segment| {
                segment.runtime.index.map(|_| {
                    // Shared memory's data, and the TLS templates of
                    // cooperative threading, are passive.
                    let passive = opts.shared_memory() || (opts.cooperative_threading() && segment.runtime.tls);
                    ((!passive).then_some(segment.runtime.address), segment.bytes.as_ref())
                })
            }),
        );
        // Stream large literal data instead of copying it into the module.
        // Code-heavy links and consumers of the complete in-memory module
        // keep the contiguous path.
        if code_offset < 256 * 1024
            && let Some(target) = bald_wasm_output::output::StageTarget::for_options(opts)
            && segments.clone().map(|(_, bytes)| bytes.len()).sum::<usize>() >= 1024 * 1024
        {
            staged = Some(target.stage(&output, segments, memory64)?);
            output.clear();
        } else {
            bald_wasm_segments::segments::emit_data(&mut output, segments, memory64)?;
        }
    } else if output_data_count != 0 {
        p.clear();
        uint(&mut p, output_data_count);
        for &(oi, di) in &passive_data {
            p.push(1);
            blob(&mut p, objects[oi].data[di].bytes);
        }
        let combined =
            || (output_segments.iter()).filter(|s| s.runtime.index.is_some() && !(pic_templates && s.runtime.tls));
        if combined_data {
            let stored_end = combined().map(|s| s.runtime.address + s.bytes.len() as u64).max().unwrap_or(0);
            let mut merged = vec![0; usize::try_from(stored_end)?];
            for segment in combined() {
                let start = segment.runtime.address as usize;
                merged[start..start + segment.bytes.len()].copy_from_slice(&segment.bytes);
            }
            p.extend([0, 0x23]);
            uint(&mut p, memory_base);
            p.push(0x0b);
            blob(&mut p, &merged);
        }
        for segment in (output_segments.iter()).filter(|s| pic_templates && s.runtime.tls) {
            if segment.runtime.index.is_some() {
                p.push(1);
                blob(&mut p, &segment.bytes);
            }
        }
        section(&mut output, 11, &p);
    }
    // As in wasm-ld, custom sections keep the order in which the inputs
    // first name them.
    let mut custom_output = Vec::<(&str, Cow<'_, [u8]>)>::new();
    let mut custom_index = hashbrown::HashMap::<&str, usize>::new();
    patcher.with_customs(|sections| -> Result<()> {
        let mut patches = Vec::new();
        for source in sections.contributions() {
            if !custom_offsets.contains_key(&source.key()) {
                continue;
            }
            let at = *custom_index.entry(source.name()).or_insert_with(|| {
                custom_output.push((source.name(), Cow::Borrowed(&[])));
                custom_output.len() - 1
            });
            if custom_strings.pool(source.key()).is_none() {
                patches.push((at, source));
            }
        }
        // Relocate every contribution at once (debug info is most of a -g
        // image), then concatenate them in input order.
        let patch = |(_, source): &(usize, _)| sections.patch(source, &code_offsets);
        let patched: Vec<Result<Vec<u8>>> = match archive_pool.as_deref() {
            Some(pool) => par.install_in(pool, |par| {
                use rayon::prelude::*;
                par.iter(&patches).map(patch).collect()
            }),
            None => patches.iter().map(patch).collect(),
        };
        for ((at, source), bytes) in patches.into_iter().zip(patched) {
            let bytes = bytes?;
            let contents = &mut custom_output[at].1;
            if contents.is_empty() {
                *contents = Cow::Owned(bytes);
            } else {
                if source.name() == "__llvm_covfun" {
                    let offset = custom_offsets[&source.key()] as usize;
                    contents.to_mut().resize(offset, 0);
                }
                contents.to_mut().extend(bytes);
            }
        }
        Ok(())
    })?;
    for pool in custom_strings.pools() {
        let bytes = Cow::Borrowed(pool.bytes.as_slice());
        match custom_index.get(pool.name.as_str()) {
            Some(&at) => custom_output[at].1 = bytes,
            None => custom_output.push((pool.name.as_str(), bytes)),
        }
    }
    drop(custom_index);
    for (section_name, bytes) in custom_output {
        p.clear();
        name(&mut p, section_name);
        p.extend_from_slice(&bytes);
        section(&mut output, 0, &p);
    }
    if opts.emit_relocs {
        bald_wasm_emit::emit::Final {
            opts,
            inputs: patcher.inputs,
            resolve: &resolve,
            symbols: &symbols,
            values: &values,
            functions,
            function_ids,
            globals: &live_globals,
            synthetic_globals: synthetic_global_ids.len(),
            synthetic_global_indices: &synthetic_global_indices,
            tags: &live_tags,
            data: &data,
            passive_data: &passive_data,
            data_addrs: &data_addrs,
            code_offsets: &code_offsets,
            custom_offsets: &custom_offsets,
            custom_strings: &custom_strings,
            strings: &strings,
            segments: &output_segments,
            imported: [imports.len(), 0, global_imports.len(), 0, tag_imports.len(), tables.imports.len()],
            dynamic_got: &dynamic_got,
            indirect_table: tables.indirect,
            wrapper_ids: &wrapper_ids,
            abi_exports,
            ctors_id: function_layout.ctors_id,
            tls_id: function_layout.tls_id,
            constructors: &constructors,
        }
        .append(&mut output)?;
    }
    timer.phase("wasm-emit");
    let placed = if opts.record_patch {
        use bald_wasm_incr_snapshot::record::{Spot, place_mapped};
        use rayon::prelude::*;
        let BodyOrdinals(bodies) = BodyOrdinals::new(functions, imports.len(), |(oi, ci)| function_ids[oi][ci])?;
        let linked: Vec<usize> = (0..objects.len()).filter(|&oi| active[oi] && oi != synthetic_object).collect();
        let placed = |oi: usize| {
            let object = &objects[oi];
            // Passive payloads and TLS templates use their segment positions.
            let spot = |di: usize| {
                if let Some(&index) = passive_ids.get(&(oi, di)) {
                    return Spot::Segment((index, 0));
                }
                let Some(address) = data_addrs[oi][di] else {
                    return Spot::Dead;
                };
                if object.data_strings[di] && strings.pool((oi, di)).is_some() {
                    return Spot::Fixed;
                }
                if opts.shared_memory() || (object.data[di].tls && (!opts.pic() || pic_templates)) {
                    return bald_wasm_incr_state::segments::data_position(address, &output_segments)
                        .map_or(Spot::Fixed, Spot::Segment);
                }
                Spot::Address(address)
            };
            place_mapped(
                object,
                opts,
                |ci| bodies.get(&(oi, ci)).copied(),
                spot,
                |element, index| {
                    let ids = if element { &element_ids } else { &passive_ids };
                    ids.get(&(oi, index)).copied()
                },
                bald_wasm_incr_state::offsets::binder(objects, oi, &bodies, |r, custom| {
                    patcher.offset_target(r, custom)
                }),
                |custom| custom_offsets.get(&(oi, custom.section)).copied(),
            )
        };
        // What keeps each import live, for a re-placing patch to check.
        let witnesses = || {
            let live = |oi: usize, di: usize| data_addrs[oi].get(di).is_some_and(Option::is_some);
            let mut names = imports.iter().map(|(import, _)| (import.module, import.name));
            let roots = (&witness_exports, &constructors[..]);
            let witnesses = bald_wasm_import_witness::find(objects, active, &resolve, roots, &live, &mut names);
            (witnesses, bald_wasm_import_witness::ordered(objects, active))
        };
        // Hashing every object's metadata is a pass over its bytes.
        Some(match archive_pool.as_deref() {
            Some(pool) => par.install_in(pool, |par| {
                par.join(|par| par.iter(&linked).map(|&oi| placed(oi)).collect(), |_| witnesses())
            }),
            None => (linked.iter().map(|&oi| placed(oi)).collect::<Vec<_>>(), witnesses()),
        })
    } else {
        None
    };
    let (placed, witnesses) = placed.map_or((None, None), |(placed, witnesses)| (Some(placed), Some(witnesses)));
    let mut linked = bald_wasm_finish::finish::finish(
        par,
        bald_wasm_finish::finish::Finish {
            function_layout,
            inputs: numbering.view(),
            archive_pool,
            features,
            native,
            global_imports,
            got,
            imports,
            opts,
            output,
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
            synthetic_wrapper_ids,
        },
    )?;
    if let Some((witnesses, ordered)) = witnesses {
        let strings = strings.pools().iter().filter_map(|p| Some((p.base?, p.bytes.len() as u64))).collect();
        (linked.facts.witnesses, linked.facts.ordered, linked.facts.strings) = (witnesses, ordered, strings);
    }
    (linked.placed, linked.data_end) = (placed, data_end);
    linked.room_limit = opts.room_limit(memory_type.memory64());
    Ok(linked)
}

#[cfg(test)]
mod tests {
    use super::BodyOrdinals;

    #[test]
    fn snapshots_reject_missing_or_imported_indices() {
        assert!(BodyOrdinals::new(&[(0, 1)], 4, |_| None).is_err());
        assert!(BodyOrdinals::new(&[(0, 1)], 4, |_| Some(3)).is_err());
    }

    #[test]
    fn snapshots_follow_runtime_bodies_and_interleaved_signature_stubs() {
        let functions = [(2, 4), (0, 1), (1, 0)];
        // Three imports, then ctor/TLS bodies, the native signature stub,
        // two runtime helpers, ordinary native bodies, and command wrappers.
        let indices = [5, 8, 9];
        let BodyOrdinals(bodies) = BodyOrdinals::new(&functions, 3, |key| {
            Some(indices[functions.iter().position(|&function| function == key)?])
        })
        .unwrap();
        assert_eq!(bodies[&(2, 4)], 2);
        assert_eq!(bodies[&(0, 1)], 5);
        assert_eq!(bodies[&(1, 0)], 6);
        assert!(!bodies.contains_key(&(0, 0)));
        // Imports alone do not add a CODE body; an ordinary module keeps
        // the same dense body numbering as before.
        for imports in [0, 3, 127, 128] {
            let BodyOrdinals(bodies) = BodyOrdinals::new(&functions, imports, |key| {
                Some(imports as u32 + functions.iter().position(|&function| function == key)? as u32)
            })
            .unwrap();
            assert_eq!([bodies[&(2, 4)], bodies[&(0, 1)], bodies[&(1, 0)]], [0, 1, 2]);
        }
    }
}
