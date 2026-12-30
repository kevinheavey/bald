use anyhow::Result;
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_input_load::InputContext;
use bald_pe_driver_types::LinkRequest;
/// Link `request`'s COFF inputs into a PE image. On success the side outputs
/// (PDB, import library, .def) are recorded for later fast relinks.
pub fn link<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    cache_commit: bald_input_cache_state::CacheCommit<'link>,
    request: &LinkRequest<'_, '_>,
    timer: &mut bald_timing::Timer,
) -> bald_error_core::Result<()> {
    bald_input_cache_state::mark_cache_stale(input_context.cache_recorder());
    let result = link_inner(par, input_context, cache_commit, request, timer).with_kind(ErrorKind::InvalidInput);
    // Emission-only links and /GL retries have no reusable image proof.
    if result.as_ref().is_ok_and(|&linked| linked) {
        bald_pe_relink_artifact::record(input_context, cache_commit, request);
    }
    timer.phase("pe-cleanup");
    result.map(|_| ())
}

/// This link wrote only side files. An image an earlier link left at the
/// output is not its result: neither a proof that a repeated link has
/// nothing to do, nor a file to touch.
fn wrote_no_image(input_context: &InputContext<'_>, cache: bald_input_cache_state::CacheCommit<'_>) {
    bald_input_cache_state::veto_null(input_context.cache_recorder());
    if let Some(stat) = cache.output_path().and_then(bald_output_stat::stat_output) {
        bald_input_cache_state::record_settled_output(cache, stat.cache_identity());
    }
}

fn link_inner<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    cache_commit: bald_input_cache_state::CacheCommit<'link>,
    request: &LinkRequest<'_, '_>,
    timer: &mut bald_timing::Timer,
) -> Result<bool> {
    if bald_pe_driver_entry::import_only::run(par, input_context, request)? {
        wrote_no_image(input_context, cache_commit);
        return Ok(false);
    }
    let pe = request.options;
    let mut implicit_ltcg = false;
    let (mut loaded, _compact_arena) = match bald_pe_driver_load::load(par, input_context, request, timer, false) {
        Err(error)
            if pe.lld_link && !pe.lld_mingw && pe.msvc_ltcg.is_none() && error.is::<bald_coff_archive::MsvcGl>() =>
        {
            // A selected default library can be the first /GL input, even
            // when /LTCG was requested and every explicit file was native.
            // Neither the toolset nor C2's transient objects are in the cache key.
            bald_input_cache_state::veto_null(input_context.cache_recorder());
            implicit_ltcg = true;
            bald_pe_driver_load::load(par, input_context, request, timer, true)?
        }
        result => result?,
    };
    // `/lldemit:llvm` or `/lldemit:asm`: what LTO emitted is the output.
    if let Some(files) = loaded.lto_emitted.take() {
        for (path, bytes) in files {
            bald_output_io::write_artifact(par, &path, &bytes, request.output_transaction)?;
        }
        wrote_no_image(input_context, cache_commit);
        return Ok(false);
    }
    if request.retry_archive_selection && !implicit_ltcg {
        // The inputs this load read with the identity the cache recorded:
        // their objects are the ones the state describes.
        let cache = input_context.cache_read();
        let known = (cache.loaded())
            .and_then(|loaded| bald_input_cache_notes::retained::RetainedNotes::decode(loaded.notes, loaded.notes_off));
        let unchanged: std::collections::HashSet<String> = known.map_or_else(Default::default, |known| {
            (cache.recorded_inputs().into_iter())
                .filter(|note| !note.racy && known.content_hash(&note.path, note.size, note.time).is_some())
                .map(|note| note.path)
                .collect()
        });
        let unchanged = |path: &std::path::Path| path.to_str().is_some_and(|path| unchanged.contains(path));
        let replayed = loaded.objects.iter().filter(|object| object.is_light()).count();
        if timer.prints_stats() && replayed > 0 {
            eprintln!("bald: pe-selection-replayed: {replayed} archive members");
        }
        let selected = bald_pe_incr_selection::Selected::capture(
            par,
            &loaded.objects,
            &loaded.paths,
            &loaded.datas,
            &loaded.imports,
            &unchanged,
        );
        if let Some(result) =
            bald_pe_driver_relink::relink::try_selected(par, input_context, cache_commit, request, timer, selected)
        {
            result?;
            return Ok(false);
        }
    }
    let proof = if pe.msvc_c2
        && !implicit_ltcg
        && input_context.storage().is_one_shot()
        && input_context.host_input_paths()
        && !input_context.verbose()
    {
        bald_pe_msvc_state::image::Image::new(request, &loaded)
    } else {
        None
    };
    if proof.as_ref().is_some_and(|p| p.hit(par, request)) {
        timer.phase("pe-c2-image-replay");
        if request.common.stats {
            eprintln!("pe-c2-output: native_links=0 image_writes=0");
        }
        return Ok(false);
    }
    let post_workers = request.worker_route.map(|route| {
        let bytes = loaded.objects.iter().fold(0u64, |total, object| total.saturating_add(object.data.len() as u64));
        finish_workers(route, bytes, pe.pdb.is_some())
    });
    let finish = move |par: &bald_par::Par| {
        // A declined patch: the full link needs replayed members' symbols.
        // Parsed in the full link's pool, not the selection replay's.
        if request.retry_archive_selection && loaded.objects.iter().any(bald_coff::CoffObject::is_light) {
            timer.phase("pe-selection-declined");
            use rayon::prelude::*;
            par.iter_mut(&mut loaded.objects).filter(|object| object.is_light()).try_for_each(|object| {
                let mut full = bald_coff::CoffObject::parse(object.name.clone(), object.data)?;
                full.origin = object.origin;
                *object = full;
                Ok::<_, bald_error_core::Error>(())
            })?;
            timer.phase("pe-selection-reparse");
        }
        bald_pe_driver_finish::finish(par, input_context, request, loaded, timer, implicit_ltcg)?;
        if pe.msvc_c2 && request.common.stats {
            eprintln!("pe-c2-output: native_links=1 image_writes=1");
        }
        if let Some(proof) = proof {
            proof.record(request);
        }
        Ok::<(), anyhow::Error>(())
    };
    if let Some(workers) = post_workers.filter(|&workers| workers != rayon::current_num_threads()) {
        let pool = bald_execution::build(rayon::ThreadPoolBuilder::new().num_threads(workers))
            .map_err(|error| bald_error::categorize(ErrorKind::Environment, error))?;
        bald_pool::install_one_shot(pool, input_context.storage().is_one_shot(), finish)
    } else {
        finish(par)
    }
    .map(|()| !implicit_ltcg)
}

/// How many workers finish a PE link that selected `bytes` of objects.
fn finish_workers(route: bald_pool_policy::PeRoute, bytes: u64, writes_pdb: bool) -> usize {
    let route = if !writes_pdb
        && bytes >= bald_pool_policy::PeRoute::EVERY_CORE_BYTES
        && bald_pool_topology::linux_hybrid_host()
    {
        route.finishing_on_every_core(bald_execution::allowed_cpus())
    } else {
        route
    };
    route.finish_workers(bytes)
}
