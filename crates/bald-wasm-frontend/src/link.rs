use anyhow::Result;
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_wasm_features::features;
use bald_wasm_options::Options;
use bald_wasm_output::output::Linked;
use bald_wasm_partial::partial;
use bald_wasm_reports::{files as report_files, reports};
use bald_wasm_resolution::link::signature_mismatch;
use bald_wasm_select::select::{make_signature_stub, normalize_import_signatures, recover_signature_mismatches};
use bald_wasm_wrap::wrap;
use hashbrown::HashSet;

pub fn link(
    opts: &Options,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    argv: &[&str],
    environment: bald_env::WorkerConfig,
    done: Option<i32>,
) -> Result<()> {
    let storage = bald_input_storage::LinkStorage::new();
    if let Some(seed) = bald_input_storage::CompactArenaSeed::reserve(storage.clone(), 1) {
        seed.install_worker(0);
    }
    let cache_paths = report_files::explicit_cache(opts).with_kind(ErrorKind::InvalidInvocation)?;
    let session = crate::relink::open(&storage, opts, argv);
    let cache = bald_input_cache_state::CacheHandles::new(session.as_ref());
    let report_files = report_files::has_files(opts);
    let thin_outputs = bald_wasm_options::thin_outputs::requested(&opts.lto_adapter);
    let record_dependencies = report_files || opts.saved_lto.is_some() || thin_outputs;
    let context =
        bald_input_load::InputContext::new(&storage, cache.recorder(), record_dependencies, opts.verbose, None)
            .with_read_cutoff(None, Some(1))
            .with_cache_paths(cache_paths);
    report_files::check_outputs(opts, cache.commit().cache_path(), &context).with_kind(ErrorKind::InvalidInvocation)?;
    let mut timer = bald_timing::Timer::new(
        opts.time || opts.stats,
        opts.time_trace.enabled(),
        std::time::Instant::now(),
        None,
        None,
    );
    let fast = |timer: &mut bald_timing::Timer| -> Result<bool> {
        let depfile = if opts.dependency_file.is_some() && !crate::relink::side_effects(opts) {
            bald_par::temp_root(|par| report_files::prepare_cached_depfile(par, opts, &context))?
        } else {
            None
        };
        let relinked = crate::relink::try_fast(opts, argv, &context, cache.commit(), timer);
        if relinked && let Some(depfile) = depfile {
            bald_par::temp_root(|par| depfile.commit(par))?;
        }
        Ok(relinked)
    };
    let few = if session.is_some() {
        let workers = opts.threads.or(environment.threads()).unwrap_or(8).min(8);
        bald_execution::build(rayon::ThreadPoolBuilder::new().num_threads(workers)).ok()
    } else {
        None
    };
    #[expect(
        clippy::disallowed_methods,
        reason = "a root: a WebAssembly fast relink starts on the pool built for it just above"
    )]
    let relinked = match few {
        Some(pool) => bald_par::Par::install(&pool, |_| fast(&mut timer)),
        None => fast(&mut timer),
    }?;
    if relinked {
        crate::relink::release_then_retain(opts, argv, cache.commit(), done);
        bald_wasm_replace_relink::settle();
        return Ok(());
    }
    let mut planned_opts = opts.clone();
    let adapter = &planned_opts.lto_adapter;
    let wants = opts.incremental
        && opts.lto_cache.is_none()
        && !(adapter.index_only.enabled() || adapter.emit_llvm || adapter.emit_asm);
    if let Some(chosen) = bald_lto_cache_dir::beside(wants, cache.commit().cache_path()) {
        planned_opts.lto_cache = Some(chosen);
        planned_opts.lto_adapter.cache_policy.get_or_insert_with(|| bald_lto_cache_dir::POLICY.to_owned());
    }
    planned_opts.replan = bald_relink_reuse::ReuseStore::Wasm.open_proven(cache.commit().read());
    planned_opts.archive_order_reuse =
        bald_relink_reuse::ReuseStore::WasmArchiveOrder.open_proven(cache.commit().read());
    planned_opts.report_transaction = report_files.then(|| std::sync::Arc::new(Default::default()));
    planned_opts.thin_outputs = thin_outputs.then(|| bald_wasm_options::thin_outputs::new(cache.commit().cache_path()));
    bald_relink_artifact::forget(&context);
    let mut files = Vec::new();
    let inputs =
        bald_wasm_load::load::LoadedInputs { context: &context, opts: &planned_opts, storage: &storage, environment };
    let linked = crate::relink::note_side_inputs(&context, &planned_opts)
        .and_then(|()| link_impl(inputs, diagnostics, &mut timer, &mut files));
    let transaction = planned_opts
        .report_transaction
        .take()
        .map(|transaction| std::sync::Arc::into_inner(transaction).expect("report writers have finished"));
    let opts = &planned_opts;
    let dependencies = if record_dependencies { context.dependencies() } else { Vec::new() };
    if let Some(transaction) = &transaction {
        if linked.is_err() {
            // An extraction report helps diagnose a failed link.
            for path in transaction.paths() {
                if opts.why_extract.as_ref() != Some(&path) {
                    transaction.discard(&path)?;
                }
            }
        }
        bald_par::temp_root(|par| {
            report_files::finish(
                par,
                opts,
                diagnostics,
                &dependencies,
                &timer,
                transaction,
                linked.is_ok(),
                cache.commit().cache_path(),
            )
        })?;
    }
    let failed_before_publish = linked.is_err();
    let result = linked.and_then(|mut linked| {
        if opts.reserves_room() && linked.staged.is_none() {
            linked.bytes = bald_wasm_room::reserve(&linked.bytes).unwrap_or(linked.bytes);
        }
        let placed = linked.placed.take().map(|placed| (placed, linked.data_end));
        let digests = bald_input_cache_state::output_digests(cache.commit().read());
        bald_par::temp_root(|par| {
            bald_wasm_publish::publish(par, opts, diagnostics, linked, digests, |files| {
                report_files::check_saved_outputs(
                    opts,
                    transaction.as_ref(),
                    &dependencies,
                    cache.commit().cache_path(),
                    files,
                )
            })
        })
        .map(|()| placed)
    });
    if let Some(transaction) = transaction
        && (result.is_ok() || failed_before_publish)
    {
        bald_par::temp_root(|par| transaction.commit(par))?;
    }
    let dependencies = report_files::dependency_order(opts, dependencies);
    let result = result.map(|placed| {
        if let Some(outputs) = &opts.thin_outputs {
            outputs.commit();
        }
        timer.phase("wasm-write");
        if opts.stats
            && let Some(reuse) = &opts.replan
        {
            reuse.report_with(opts.archive_order_reuse.as_deref());
        }
        bald_par::temp_root(|par| {
            bald_input_cache_store::settle_output_before_release(par, cache.commit(), done.is_some())
        });
        if let Some(fd) = done {
            let _ = bald_subprocess::notify_parent(fd);
        }
        crate::relink::retain(opts, argv, cache.commit());
        timer.phase("wasm-retain");
        // Seal the map before the cache is published: a link that starts
        // once it is, while this one still finishes, must find the map too.
        let map_manifest = opts.map.as_ref().and_then(|_| bald_relink_artifact::input_manifest(cache.commit().read()));
        if let Some(((cache, map), manifest)) = cache.commit().cache_path().zip(opts.map.as_ref()).zip(map_manifest) {
            bald_par::temp_root(|par| bald_relink_artifact::save(par, cache, &opts.output, map, manifest));
        }
        crate::relink::finish(&context, cache.commit(), diagnostics.warnings() > 0, opts, argv, dependencies);
        timer.phase("wasm-cache");
        crate::relink::record(opts, cache.commit(), &files, placed);
        timer.phase("wasm-snapshot");
        if let Some(reuse) = &opts.archive_order_reuse {
            reuse.save();
        }
        if let Some(reuse) = &opts.replan {
            reuse.save();
        }
    });
    timer.phase("wasm-finish");
    result
}

fn link_impl<'a>(
    inputs: bald_wasm_load::load::LoadedInputs<'_, 'a>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    timer: &mut bald_timing::Timer,
    files: &mut Vec<bald_wasm_incr_snapshot::record::InputFile<'a>>,
) -> Result<Linked> {
    let (opts, storage, context) = (inputs.opts, inputs.storage, inputs.context);
    let bald_wasm_load::load::Loaded {
        archive_pool,
        environment,
        input_names,
        lazy,
        lazy_positions,
        bitcode_positions,
        libraries,
        library_positions,
        lto,
        objects,
        shared_definitions,
        stubs,
        files: input_files,
        skipped_members,
    } = bald_par::temp_root(|par| bald_wasm_load::load::run(par, inputs))?;
    for member in skipped_members {
        diagnostics.warn(format_args!("archive member '{member}' is neither Wasm object file nor LLVM bitcode"));
    }
    *files = input_files;
    if let Some(outputs) = &opts.thin_outputs {
        let dependencies = context.dependencies();
        outputs.inputs.with(|inputs| *inputs = dependencies);
    }
    let Some(bald_wasm_archive_resolve::archive_resolve::Resolved {
        lazy_data,
        stubs,
        mut active,
        archive_pool,
        mut defs,
        duplicate_warnings,
        extraction_rows,
        lazy,
        mut objects,
        mut roots,
        shared_definitions,
        variants,
        wrapped,
        lto_rounds: _,
        lto_toolchain,
    }) = bald_par::temp_root(|par| {
        bald_wasm_archive_resolve::archive_resolve::run(
            par,
            bald_wasm_archive_resolve::archive_resolve::ResolvedInputs {
                archive_pool,
                diagnostics,
                environment,
                input_names,
                lazy,
                lazy_positions,
                bitcode_positions,
                library_positions,
                lto,
                objects,
                opts,
                shared_definitions,
                storage,
                stubs,
                timer,
            },
        )
    })?
    else {
        return Ok(Linked::new(Vec::new()));
    };
    if let Some(toolchain) = lto_toolchain {
        crate::relink::note_toolchain(context, opts, &toolchain);
    }
    let effective_opts = opts.with_resolved_wraps(&wrapped);
    let opts = effective_opts.as_ref();
    bald_par::temp_root(|par| reports::extracted(par, opts, &extraction_rows))?;
    timer.phase("wasm-resolution");
    drop(lazy);
    let mut definition_stubs = HashSet::new();
    let mut suppressed_exports = HashSet::new();
    for warning in duplicate_warnings {
        diagnostics.warn(format_args!("{warning}"));
    }
    for (name, resolution) in variants {
        for object in &mut objects {
            let indices: Vec<_> = object
                .symbols
                .iter_mut()
                .filter(|s| s.kind == 0 && s.name == name)
                .map(|symbol| {
                    symbol.flags &= !0x20;
                    symbol.index
                })
                .collect();
            object.exports.retain(|(_, index)| !indices.contains(index));
        }
        if resolution.primary_loses {
            suppressed_exports.insert(name.clone());
        }
        for (variant, refs) in resolution.stubs {
            let message = signature_mismatch(&objects, &name, variant, resolution.selected)?;
            diagnostics.warn(format_args!("{message}"));
            for r in refs {
                make_signature_stub(&mut objects, r, storage)?;
                definition_stubs.insert(r);
            }
        }
    }
    roots.retain(|name| !suppressed_exports.contains(name));
    // LLD checks the original declarations before wrapping redirects them.
    // A redirected reference then takes the wrapper's import attributes.
    if !opts.wrap.is_empty()
        && objects.iter().zip(&active).any(|(object, &active)| {
            active && object.import_constraints.iter().any(|&si| opts.wrap.contains(object.symbols[si].name))
        })
    {
        bald_wasm_import_names::import_names(&objects, &active, &defs)?;
    }
    wrap::apply(&wrapped, opts.relocatable(), &mut objects, &mut active, &mut defs, storage)?;
    normalize_import_signatures(&mut objects, &active, &defs)?;
    if opts.relocatable() {
        recover_signature_mismatches(&mut objects, &active, &defs, diagnostics, storage, None, None)?;
        // As in wasm-ld, a partial link holds --export to the same
        // unresolved-symbol policy as a final link.
        let mut export_errors = Vec::new();
        for name in roots.iter().filter(|name| opts.exports.contains(name)) {
            let defined = defs.get(name).is_some_and(|&(o, s)| !objects[o].symbols[s].undefined());
            if defined || !opts.reports_unresolved() {
                continue;
            }
            bald_wasm_select::select::missing_export(opts, diagnostics, name, &mut export_errors);
        }
        timer.phase("wasm-partial-prepare");
        let features = features::collect_after(opts, &objects, &active, export_errors)?;
        let result = bald_par::temp_root(|par| partial::link(par, opts, &objects, &active, &defs, &roots, features));
        timer.phase("wasm-partial-link");
        return result;
    }
    let (prepared, features) = bald_par::temp_root(|par| {
        bald_wasm_gc_roots::prepare(
            par,
            bald_wasm_gc_types::LiveInputs {
                active,
                archive_pool,
                definition_stubs,
                defs,
                diagnostics,
                libraries,
                objects,
                opts,
                roots,
                storage,
                suppressed_exports,
                timer,
            },
        )
    })?;
    let bald_wasm_gc_types::Live {
        selection:
            bald_wasm_gc_types::SelectionState {
                linker_names,
                active,
                address_limit,
                archive_pool,
                defs,
                dtors,
                exports,
                libraries,
                memory64,
                objects,
                pointer_type,
                resolution_cache,
                runtime_exports,
                section_bounds,
                signature_stubs,
                synthetic_object,
                table64,
                want_ctors,
            },
        constructors,
        live_code,
        live_data,
        live_globals,
        live_symbols,
        live_tags,
        tls_type,
        get_tls_base_type,
        type_maps,
        types,
        void_type,
    } = bald_par::temp_root(|par| bald_wasm_gc_walk::walk(par, prepared))?;
    reports::garbage_collection(opts, &objects, &active, &live_code, &live_data, &live_globals, &live_tags);
    let bald_wasm_imports::imports::Imports {
        active,
        collected_tls,
        defs,
        dynamic_got,
        exports,
        global_imports,
        imports,
        init_tls,
        libraries,
        live_code,
        live_data,
        memory64,
        objects,
        pointer_type,
        resolution_cache,
        symbols,
        synthetic_global_ids,
        synthetic_globals,
        table64,
        tag_imports,
        type_maps,
        values,
        want_ctors,
        weak_functions,
    } = bald_wasm_imports::imports::run(bald_wasm_imports::imports::ImportsInputs {
        lazy_data,
        active,
        defs,
        diagnostics,
        exports,
        libraries,
        live_code,
        live_data,
        live_globals: &live_globals,
        live_symbols,
        memory64,
        objects,
        opts,
        pointer_type,
        resolution_cache,
        shared_definitions,
        table64,
        timer,
        tls_type,
        get_tls_base_type,
        type_maps,
        want_ctors,
        stubs,
        linker_names,
    })?;
    reports::synthetic_garbage_collection(
        opts,
        &objects,
        &active,
        want_ctors || !constructors.is_empty(),
        &(weak_functions.iter()).map(|stub| objects[stub.symbol.0].symbols[stub.symbol.1].name).collect(),
        |name| bald_wasm_imports::imports::defines(&synthetic_global_ids, name) || defs.contains_key(name),
        &collected_tls,
    );
    let bald_wasm_memory_types::Memory {
        memory:
            bald_wasm_memory_types::MemoryState {
                active,
                address_limit,
                archive_pool,
                commons,
                data,
                data_addrs,
                data_end,
                defs,
                element_ids,
                function_ids,
                functions,
                global_imports,
                imports,
                init_flag,
                memory_type,
                live_globals,
                live_tags,
                passive_data,
                passive_elements,
                passive_ids,
                resolution_cache,
                retained_dwarf,
                stack_top,
                strings,
                symbols,
                synthetic_globals,
                synthetic_object,
                tag_imports,
                tls_alignment,
                tls_base,
                tls_size,
                values,
                weak_functions,
            },
        ctors_id,
        tls_id,
        weak_start,
    } = bald_wasm_memory_values::assign(bald_wasm_memory_layout::layout(bald_wasm_memory_types::MemoryInputs {
        active,
        address_limit,
        archive_pool,
        defs,
        global_imports,
        imports,
        init_tls,
        live_code,
        live_data,
        live_globals,
        live_tags,
        memory64,
        objects: &objects,
        opts,
        resolution_cache,
        section_bounds,
        symbols,
        synthetic_globals,
        synthetic_object,
        tag_imports,
        values,
        weak_functions,
    })?)?;
    bald_par::temp_root(|par| {
        bald_wasm_image::image::image(
            par,
            bald_wasm_image_layout::layout::Image {
                active,
                address_limit,
                archive_pool,
                commons,
                constructors,
                ctors_id,
                data,
                data_addrs,
                data_end,
                defs,
                dtors,
                dynamic_got,
                element_ids,
                exports,
                features,
                function_ids,
                functions,
                global_imports,
                imports,
                init_flag,
                memory_type,
                libraries,
                live_globals,
                live_tags,
                objects: &objects,
                opts,
                passive_data,
                passive_elements,
                passive_ids,
                pointer_type,
                resolution_cache,
                retained_dwarf,
                runtime_exports,
                signature_stubs,
                stack_top,
                strings,
                symbols,
                synthetic_global_ids,
                synthetic_globals,
                synthetic_object,
                table64,
                tag_imports,
                timer,
                tls_alignment,
                tls_base,
                tls_id,
                tls_size,
                tls_type,
                type_maps,
                types,
                values,
                void_type,
                want_ctors,
                weak_functions,
                weak_start,
            },
        )
    })
}
