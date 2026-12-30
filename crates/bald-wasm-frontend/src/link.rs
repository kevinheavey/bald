use anyhow::Result;
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_wasm_dso::dso::ExportType;
use bald_wasm_features::features;
use bald_wasm_options::Options;
use bald_wasm_output::output::Linked;
use bald_wasm_partial::partial;
use bald_wasm_report_files as report_files;
use bald_wasm_reports::reports;
use bald_wasm_resolution::link::signature_mismatch;
use bald_wasm_signature_stubs::{
    declare_absorbed_definitions, make_signature_stub, normalize_import_signatures, recover_signature_mismatches,
    stub_unwrapped_variants, symbols_named, unexport,
};
use bald_wasm_wrap::wrap;
use hashbrown::HashSet;
use std::collections::BTreeSet;

pub fn link(
    par: &bald_par::Par,
    opts: &Options,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    argv: &[&str],
    environment: bald_env::WorkerConfig,
    done: Option<bald_subprocess::Completion>,
    rollback: &bald_output_renamed::Rollback,
) -> Result<()> {
    let storage = bald_input_storage::LinkStorage::new();
    if let Some(seed) = bald_input_storage::CompactArenaSeed::reserve(storage.clone(), 1) {
        seed.install_worker(0);
    }
    let cache_paths = report_files::explicit_cache(opts).with_kind(ErrorKind::InvalidInvocation)?;
    let session = crate::relink::open(&storage, opts, argv).map(|session| session.with_rollback(rollback));
    let kept = bald_input_cache_state::CacheHandles::new(session.as_ref()).commit();
    let plain = bald_wasm_cache_policy::plain(opts, kept, || opts.direct_input_args(argv));
    let session = session.as_ref().filter(|_| plain.is_none());
    let (opts, unpatched) = (plain.as_ref().unwrap_or(opts), plain.is_some());
    let cache = bald_input_cache_state::CacheHandles::new(session);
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
    let fast = |par: &bald_par::Par, timer: &mut bald_timing::Timer| -> Result<bool> {
        let depfile = if opts.dependency_file.is_some() && !crate::relink::side_effects(opts) {
            report_files::prepare_cached_depfile(par, opts, &context)?
        } else {
            None
        };
        let relinked = crate::relink::try_fast(par, opts, argv, &context, cache.commit(), timer);
        if relinked && let Some(depfile) = depfile {
            bald_wasm_options::remove_superseded(depfile.commit(par)?);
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
        Some(pool) => bald_par::Par::install(&pool, |par| fast(par, &mut timer)),
        None => fast(par, &mut timer),
    }?;
    if relinked {
        rollback.keep_restored();
        crate::relink::release_then_retain(par, opts, argv, cache.commit(), done);
        bald_wasm_replace_relink::settle();
        return Ok(());
    }
    let mut planned_opts = opts.clone();
    let adapter = &planned_opts.lto_adapter;
    let wants = opts.incremental
        && opts.lto_cache.is_none()
        && !(adapter.index_only.enabled() || adapter.emit_llvm || adapter.emit_asm)
        && !crate::relink::reports_modules(opts);
    if let Some(chosen) = bald_lto_cache_dir::beside(wants, cache.commit().cache_path()) {
        planned_opts.lto_cache = Some(chosen);
        planned_opts.lto_adapter.use_own_cache();
    }
    if bald_wasm_cache_policy::rests(opts, cache.commit()) {
        // The cache is still kept, under this link's keys: it proves null links.
        (planned_opts.incremental, planned_opts.record_patch) = (false, false);
    }
    planned_opts.replan = bald_relink_reuse::ReuseStore::Wasm.open_proven(cache.commit().read());
    let reports = report_files.then(bald_wasm_options::ReportBatch::default);
    planned_opts.report_writer = reports.as_ref().map(|batch| batch.writer());
    planned_opts.thin_outputs = thin_outputs.then(|| bald_wasm_options::thin_outputs::new(cache.commit().cache_path()));
    bald_relink_artifact::forget(&context);
    let mut files = Vec::new();
    let inputs =
        bald_wasm_load::load::LoadedInputs { context: &context, opts: &planned_opts, storage: &storage, environment };
    let linked = crate::relink::note_side_inputs(par, &context, &planned_opts)
        .and_then(|()| link_impl(par, inputs, diagnostics, &mut timer, &mut files));
    planned_opts.report_writer = None;
    let transaction = reports.map(|batch| batch.finish()).transpose()?;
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
        report_files::finish(
            par,
            opts,
            diagnostics,
            (&dependencies, &context.piped.all()),
            &timer,
            transaction,
            linked.is_ok(),
            cache.commit().cache_path(),
        )?;
    }
    let failed_before_publish = linked.is_err();
    let result = linked.and_then(|mut linked| {
        if opts.reserves_room()
            && let bald_wasm_output::output::Image::Full(bytes) = &mut linked.image
            && let Some(reserved) = bald_wasm_room::reserve(bytes)
        {
            *bytes = reserved;
        }
        let facts = std::mem::take(&mut linked.facts);
        let placed = linked.placed.take().map(|placed| (placed, (linked.data_end, linked.room_limit), facts));
        let digests = bald_input_cache_state::output_digests(cache.commit().read());
        bald_wasm_publish::publish(par, opts, diagnostics, linked, digests, |files| {
            report_files::check_saved_outputs(
                opts,
                transaction.as_ref(),
                &dependencies,
                cache.commit().cache_path(),
                files,
            )
        })
        .map(|()| placed)
    });
    if let Some(transaction) = transaction
        && (result.is_ok() || failed_before_publish)
    {
        bald_wasm_options::remove_superseded(transaction.commit(par)?);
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
            reuse.report();
        }
        bald_input_cache_store::settle_output_before_release(par, cache.commit(), done.is_some());
        let map = opts.map.as_deref().filter(|map| {
            let generation = context.cache_recorder().next_generation();
            let cache = cache.commit().read();
            !bald_relink_artifact::map::record_at_once(par, cache, generation, &opts.module.output, map)
        });
        let written = map.and_then(bald_relink_artifact::map::identity);
        if unpatched {
            bald_wasm_cache_policy::note_plain(kept);
        }
        rollback.keep_restored();
        if let Some(completion) = done {
            let _ = bald_subprocess::notify_parent(completion);
        }
        crate::relink::retain(par, opts, argv, cache.commit());
        timer.phase("wasm-retain");
        // Seal the map before the cache is published: a link that starts
        // once it is, while this one still finishes, must find the map too.
        if let Some(map) = map {
            let (cache, output) = (cache.commit().read(), &opts.module.output);
            let generation = context.cache_recorder().next_generation();
            bald_relink_artifact::map::record_released(par, cache, generation, (output, map), written);
        }
        let mapped: Vec<_> = cache.commit().read().with_recorded_inputs(|notes| {
            (notes.iter().filter(|note| !note.stable))
                .map(|note| (context.resolve(std::path::Path::new(&note.path)).into_owned(), note.size, note.time))
                .collect()
        });
        crate::relink::finish(par, &context, cache.commit(), diagnostics.warnings() > 0, opts, argv, dependencies);
        timer.phase("wasm-cache");
        crate::relink::record(opts, cache.commit(), &files, placed, &mapped);
        timer.phase("wasm-snapshot");
        if let Some(reuse) = &opts.replan {
            reuse.save();
        }
        bald_wasm_cache_policy::sweep(kept);
    });
    timer.phase("wasm-finish");
    result
}

fn link_impl<'a>(
    par: &bald_par::Par,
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
        stub_requirements,
        files: input_files,
        skipped_members,
    } = bald_wasm_load::load::run(par, inputs)?;
    bald_wasm_load::load::warn_skipped(diagnostics, &skipped_members);
    *files = input_files;
    if let Some(outputs) = &opts.thin_outputs {
        let dependencies = context.dependencies();
        outputs.inputs.with(|inputs| *inputs = dependencies);
    }
    let phases = std::cell::RefCell::new(&mut *timer);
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
        lto_toolchain,
        ir_references,
    }) = bald_wasm_archive_resolve::archive_resolve::run(
        par,
        bald_wasm_archive_resolve::archive_resolve::ResolvedInputs {
            archive_pool,
            diagnostics,
            environment,
            input_names,
            lazy,
            lazy_positions,
            bitcode_positions,
            // A library defines, at its position, the names no earlier one does.
            library_inputs: (library_positions.into_iter().zip(&libraries).enumerate())
                .map(|(index, (at, library))| {
                    let first = |name: &&String| shared_definitions.get(name.as_str()) == Some(&index);
                    (at, library.export_order.iter().filter(first).cloned().collect())
                })
                .collect(),
            lto,
            objects,
            opts,
            shared_definitions,
            storage,
            stubs,
            phase: &|name| phases.borrow_mut().phase(name),
        },
    )?
    else {
        return Ok(Linked::new(Vec::new()));
    };
    if let Some(toolchain) = lto_toolchain {
        crate::relink::note_toolchain(context, opts, &toolchain);
    }
    let effective_opts = opts.with_resolved_wraps(&wrapped);
    let opts = effective_opts.as_ref();
    reports::extracted(par, opts, &extraction_rows)?;
    timer.phase("wasm-resolution");
    drop(lazy);
    let mut definition_stubs = HashSet::new();
    let mut suppressed_exports = HashSet::new();
    for warning in duplicate_warnings {
        diagnostics.warn(format_args!("{warning}"));
    }
    // Import spellings are checked against the definitions wasm-ld met, before
    // losing variants become stubs; the stubs' references are then unconstrained.
    let constrained = |o: &bald_wasm_object::object::Object, si: usize| variants.contains_key(o.symbols[si].name);
    if (objects.iter().zip(&active)).any(|(o, &a)| a && o.import_constraints.iter().any(|&si| constrained(o, si))) {
        let ir =
            bald_wasm_import_names::check_before_stubs(&objects, &active, &defs, |name| variants.contains_key(name))?;
        for object in &mut objects {
            let keep: Vec<usize> = (object.import_constraints.iter().copied())
                .filter(|&si| !constrained(object, si) || ir.contains(object.symbols[si].name))
                .collect();
            object.import_constraints = keep;
        }
    }
    // wasm-ld's --wrap redirects the references bound to the variant that held the name before LTO. When it loses,
    // they reach the wrapper, not a trap, the selected variant's stay put, and __real_ reaches the trap.
    let (mut kept, mut trapped_reals) = (HashSet::new(), HashSet::new());
    let variant_symbols = symbols_named(&objects, variants.keys().map(String::as_str));
    for (name, resolution) in variants {
        let split = resolution.wrapped_stub.is_some() && wrapped.names().contains(&name);
        // wasm-ld keeps the exports of the variant that holds the name, unless
        // that variant loses to the first definition.
        let losing: HashSet<(usize, usize)> =
            resolution.stubs.iter().flat_map(|(_, refs)| refs.iter().copied()).collect();
        if let Some(refs) = variant_symbols.get(name.as_str()) {
            unexport(&mut objects, refs, |r| resolution.primary_loses || losing.contains(r));
        }
        if resolution.primary_loses {
            suppressed_exports.insert(name.clone());
        }
        declare_absorbed_definitions(&mut objects, resolution.selected, &resolution.selected_refs)?;
        if split {
            kept.extend(resolution.selected_refs);
            trapped_reals.insert(format!("__real_{name}"));
        }
        for (k, (variant, refs)) in resolution.stubs.into_iter().enumerate() {
            let message = signature_mismatch(&objects, &name, variant, resolution.selected)?;
            diagnostics.warn(format_args!("{message}"));
            if split && resolution.wrapped_stub == Some(k) {
                continue;
            }
            for r in refs {
                make_signature_stub(&mut objects, r, storage)?;
                definition_stubs.insert(r);
            }
        }
    }
    if !opts.relocatable() {
        bald_wasm_import_names::check_library_kinds(&libraries, &objects, &defs)?;
    }
    roots.retain(|name| !suppressed_exports.contains(name));
    // LLD checks the original declarations before wrapping redirects them, after a call of another type reset the
    // declarations met before it. A redirected reference then takes the wrapper's import attributes.
    if !opts.wrap.is_empty()
        && objects.iter().zip(&active).any(|(object, &active)| {
            active && object.import_constraints.iter().any(|&si| opts.wrap.contains(object.symbols[si].name))
        })
    {
        bald_wasm_import_names::check_retyped(&objects, &active, &defs)?;
    }
    // So too it fails a wrapped name that nothing defines and code calls
    // with two signatures (handleSymbolVariants before wrapSymbols).
    if !opts.wrap.is_empty() {
        let names: HashSet<&str> = wrapped.names().iter().map(String::as_str).collect();
        bald_wasm_import_names::signature_conflicts(&objects, &active, |r| {
            let name = objects[r.0].symbols[r.1].name;
            if names.contains(name) && !defs.contains_key(name) { r } else { (usize::MAX, usize::MAX) }
        })?;
    }
    // Variants that split before LTO are resolved above: their __real_ traps.
    let split = |name: &str| !trapped_reals.is_empty() && trapped_reals.contains(&format!("__real_{name}"));
    let unsplit: Vec<&str> = wrapped.names().iter().map(String::as_str).filter(|name| !split(name)).collect();
    stub_unwrapped_variants(&mut objects, &active, &defs, &unsplit, diagnostics, storage, &mut definition_stubs)?;
    wrap::apply(&wrapped, opts.relocatable(), &mut objects, &mut active, &mut defs, storage, &kept)?;
    for oi in (0..objects.len()).filter(|&oi| active[oi] && !trapped_reals.is_empty()) {
        for si in 0..objects[oi].symbols.len() {
            let s = &objects[oi].symbols[si];
            let alias = defs.get(s.name) == Some(&(oi, si));
            if s.kind == 0 && s.undefined() && !s.local() && !alias && trapped_reals.contains(s.name) {
                make_signature_stub(&mut objects, (oi, si), storage)?;
                definition_stubs.insert((oi, si));
            }
        }
    }
    normalize_import_signatures(par, archive_pool.as_deref(), &mut objects, &active, &defs, |name| {
        let name = wrap::output_name(opts, name);
        let library = &libraries[*shared_definitions.get(name)?];
        match library.exports[name].kind {
            ExportType::Function(ty) if opts.diagnostics.check_shared_signatures => Some((&library.types, ty)),
            ExportType::Function(_) | ExportType::Global(_) | ExportType::Tag(_) => None,
        }
    })?;
    if opts.relocatable() {
        recover_signature_mismatches(&mut objects, &active, &defs, diagnostics, storage, (None, None), &ir_references)?;
        // As in wasm-ld, a partial link holds --export to the same unresolved-symbol policy as a final link.
        let mut export_errors = Vec::new();
        let defined = |name: &str| defs.get(name).is_some_and(|&(o, s)| !objects[o].symbols[s].undefined());
        let mut exports = None;
        let mut missing = BTreeSet::new();
        for name in roots.iter().filter(|name| !defined(name)) {
            if !exports.get_or_insert_with(|| opts.exports.iter().collect::<HashSet<_>>()).contains(name) {
                // A stub library's dependency, as in a final link.
                if name != "__wasm_call_dtors" {
                    missing.insert(name.clone());
                }
            } else if opts.reports_unresolved() {
                bald_wasm_select::select::missing_export(opts, diagnostics, name, &mut export_errors);
            }
        }
        if !missing.is_empty() {
            let errors = bald_wasm_gc_roots::missing_dependencies(missing, &stub_requirements, &objects);
            return Err(bald_error::resolution(diagnostics.apply_error_limit(errors).join("\n\n")));
        }
        timer.phase("wasm-partial-prepare");
        let features = features::collect_after(opts, &objects, &active, export_errors)?;
        let result = partial::link(par, opts, &objects, &active, &defs, &roots, features);
        timer.phase("wasm-partial-link");
        return result;
    }
    let (prepared, features, missing) = bald_wasm_gc_roots::prepare(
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
            ir_references: &ir_references,
            stub_requirements: &stub_requirements,
        },
    )?;
    let failed = |later| match missing.is_empty() {
        true => later,
        false => bald_wasm_gc_roots::missing_exports(opts, missing.clone(), Some(later)),
    };
    let bald_wasm_gc_types::Live {
        mut selection,
        constructors,
        live_code,
        live_data,
        live_globals,
        live_symbols,
        live_tags,
        tls_type,
        get_tls_base_type,
        types,
        void_type,
    } = bald_wasm_gc_walk::walk(par, prepared).map_err(failed)?;
    reports::garbage_collection(
        opts,
        selection.objects.view().objects(),
        selection.objects.view().active(),
        &live_code,
        &live_data,
        &live_globals,
        &live_tags,
    );
    let bald_wasm_imports::imports::Imports {
        collected_tls,
        dynamic_got,
        global_imports,
        imports,
        init_tls,
        symbols,
        synthetic_global_ids,
        synthetic_globals,
        tag_imports,
        values,
        weak_functions,
        stub_aliases,
    } = bald_wasm_imports::imports::run(bald_wasm_imports::imports::ImportsInputs {
        selection: &mut selection,
        lazy_data,
        diagnostics,
        live_code: &live_code,
        live_data: &live_data,
        live_globals: &live_globals,
        live_symbols,
        opts,
        shared_definitions,
        timer,
        tls_type,
        get_tls_base_type,
        stubs,
        constructors: &constructors,
        ir_references: &ir_references,
    })
    .map_err(failed)?;
    if !missing.is_empty() {
        return Err(bald_wasm_gc_roots::missing_exports(opts, missing, None));
    }
    let bald_wasm_gc_types::SelectionState {
        linker_names,
        active: (),
        address_limit,
        archive_pool,
        defs,
        dtors,
        exports,
        libraries,
        memory64,
        objects: mut numbered,
        pointer_type,
        resolution_cache,
        runtime_exports,
        section_bounds,
        signature_stubs,
        suppressed_exports: _,
        heap_referenced,
        synthetic_object,
        table64,
        want_ctors,
    } = selection;
    drop(linker_names);
    let numbering = numbered.for_layout();
    let objects = numbering.objects();
    reports::synthetic_garbage_collection(
        opts,
        objects,
        numbering.active(),
        want_ctors || !constructors.is_empty(),
        &(weak_functions.iter())
            .map(|stub| objects[stub.symbol.0].symbols[stub.symbol.1].name)
            .chain(stub_aliases.iter().map(|&(name, _)| name))
            .collect(),
        |name| bald_wasm_import_names::synthetic::defines(&synthetic_global_ids, name) || defs.contains_key(name),
        &collected_tls,
    )?;
    let bald_wasm_memory_types::Memory { memory, provisional } =
        bald_wasm_memory_values::assign(bald_wasm_memory_layout::layout(bald_wasm_memory_types::MemoryInputs {
            resolved: bald_wasm_memory_types::ResolvedInputs {
                address_limit,
                archive_pool,
                defs,
                global_imports,
                imports,
                live_tags,
                resolution_cache,
                symbols,
                synthetic_globals,
                synthetic_object,
                tag_imports,
                values,
                weak_functions,
                stub_aliases,
            },
            heap_referenced,
            init_tls,
            live_code,
            live_data,
            live_globals,
            memory64,
            inputs: numbering.activity(),
            opts,
            section_bounds,
        })?)?;
    bald_wasm_image::image::image(
        par,
        bald_wasm_image_layout::layout::Image {
            memory,
            constructors,
            diagnostics,
            dtors,
            dynamic_got,
            exports,
            features,
            libraries,
            numbering,
            opts,
            pointer_type,
            runtime_exports,
            signature_stubs,
            synthetic_global_ids,
            table64,
            timer,
            tls_type,
            types,
            void_type,
            want_ctors,
        },
        provisional,
    )
}
