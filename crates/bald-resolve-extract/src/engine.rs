use crate::{Roots, Selection};
use anyhow::Result;
use bald_error::implementation::integer_context as int_context;
use bald_input_materialize::PreParsed;
use bald_input_types::FileId;
use bald_performance_policy::extraction::PRODUCTION as EXTRACTION;
use bald_resolve_extract_chosen::{Chosen, forget_attempt};
use bald_resolve_extract_demand::DemandScan;
use bald_resolve_extract_expressions as expressions;
use bald_resolve_extract_held as held;
use bald_resolve_extract_members::metadata::{self, try_collect_lazy_metadata};
use bald_resolve_extract_members::{MemberResolver, ResolvedMembers, resolve_lazy_members};
use bald_resolve_extract_pipeline::{Pipeline, drain_with_pipeline};
use bald_resolve_extract_queue::QueueEntry;
use bald_resolve_extract_replay::Memo;
use bald_resolve_extract_seed_inputs::FileSeed;
use bald_resolve_extract_seeds::{activation, collect_eager_seeds, shadows::dso_shadows};
use bald_resolve_extract_shadows::DsoShadows;
use bald_resolve_extract_types::expressions::Provide;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, WhyExtract, WhyReferrer, eager_inputs};
use bald_resolve_extract_walks::lists::MemberLists;
use bald_resolve_extract_worklist::restarts::{self, Known};
use bald_resolve_extract_worklist::{
    CodegenSeeds, Worklist, apply_definitions, drop_defined_command_line_seeds, hold_as_needed_libraries,
    initial_choice, keeps_seed, queue_file_seeds, read_definitions, restart_on_conflict, seed_command_line, seed_late,
};
use bald_resolve_group_libraries::Libraries;
use bald_resolve_lazy_table::{LazyTable, build_lazy_table_query_for_driver};
use bald_wrap_rename::build_wrap_rename;
use std::sync::atomic::AtomicBool;
/// The selection and the unused --as-needed libraries whose references drew in archive members.
pub(super) fn select<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&crate::OnParsed<'_, 'link>>,
    why: Option<&mut Vec<WhyExtract<'link>>>,
    catalog: Option<&mut Option<bald_resolve_extract_demand::DemandCatalog>>,
    values: Option<&[Provide]>,
    globs: Option<(&[String], usize)>,
) -> Result<(Selection, Vec<usize>)> {
    let provisional = values.is_some();
    let values = values.unwrap_or_else(|| roots.expressions.map_or(&[], |plan| plan.provides.as_slice()));
    let expanded = expressions::prepare(files, roots.undefined, roots.expressions, |plan| {
        let mut reading = roots;
        reading.expressions = Some(plan);
        select(par, storage, files, reading, pre, None, None, None, Some(values), globs).map(|(mut selection, _)| {
            expressions::retain_defined_libraries(files, roots.expressions, &mut selection.live, |libraries, live| {
                bald_resolve_extract_demand::as_needed_libraries_demanded(
                    par,
                    storage.name_hash().keys(),
                    files,
                    libraries,
                    live,
                    &mut DemandScan::requesting(par, storage.name_hash().keys(), roots.requested()),
                )
            });
            selection.live
        })
    })?;
    let roots = Roots { expressions: expanded.as_ref().or(roots.expressions), ..roots };
    u32::try_from(files.len()).map_err(|e| int_context(e, "linker input count exceeds u32"))?;
    let name_hash_keys = storage.name_hash().keys();
    let mut live = eager_inputs(files);
    if live.iter().all(|is_live| *is_live) && roots.expressions.is_none_or(|p| p.externs.is_empty()) {
        if provisional && !roots.ld_lld {
            let mut scan = DemandScan::requesting(par, name_hash_keys, roots.requested());
            held::retain_libraries(par, name_hash_keys, files, values, &mut live, &mut scan);
        }
        return Ok((Selection::eager(live), Vec::new()));
    }
    let Roots {
        undefined,
        expressions,
        definitions,
        forced,
        wrap,
        lto,
        ld_lld,
        keep_commons,
        skip_backward,
        skip_backward_from_dsos,
        excluded_libraries,
        record_load_order,
    } = roots;
    let forced_roots =
        bald_resolve_extract_types::roots::early_undefined_roots(files, forced, wrap.is_empty() && lto.count == 0);
    let forced = forced_roots.as_deref().unwrap_or(forced);
    let wrap_rename = build_wrap_rename(storage, if ld_lld { &[] } else { wrap });
    let rename = |name: &[u8]| wrap_rename.get(name).copied();
    let wrap_queries = expressions::query_names(ld_lld, wrap, undefined, expressions);
    let query_undefined = if wrap_queries.is_empty() { undefined } else { &wrap_queries };
    let lazy_metadata = try_collect_lazy_metadata(par, files, pre)
        .map_err(|index| anyhow::anyhow!("input {index} has inconsistent lazy symbol metadata"))?;
    let filter_queries = ld_lld || (definitions.is_empty() && forced.is_empty() && lto.count == 0);
    let mut lazy = build_lazy_table_query_for_driver(
        par,
        name_hash_keys,
        files,
        &lazy_metadata,
        filter_queries.then_some(|| {
            bald_resolve_queries::NameQueries::collect_if_worthwhile(
                par,
                name_hash_keys,
                files,
                query_undefined,
                &rename,
                lazy_metadata.iter().map(|(_, count)| count).sum(),
            )
        }),
        ld_lld,
    );
    let initial = globs.map_or(undefined, |(_, start)| &undefined[..start]);
    let wrapped_roots = expressions::wrapped_roots(ld_lld, files, initial, wrap);
    let undefined = if wrapped_roots.is_empty() { initial } else { &wrapped_roots };
    expressions::configure_table(&mut lazy, ld_lld, skip_backward, skip_backward_from_dsos, keep_commons);
    // The final selection's table and rows stay with the link (`bald_resolve_name_keys`).
    let lazy = bald_resolve_name_keys::keep(storage, lazy, !provisional);
    let fixed = (!provisional && catalog.is_none() && globs.is_none()).then_some(&roots);
    let mut scan = DemandScan::for_selection(
        par,
        name_hash_keys,
        files,
        &lazy,
        (&wrap_rename, fixed),
        lto.library_rescan.is_some(),
        (values, roots.requested()),
    );
    let common_names = bald_resolve_extract_shadows::common_names::potential(name_hash_keys, files, &lazy);
    let mut file_seeds = collect_eager_seeds(
        par,
        name_hash_keys,
        files,
        &lazy,
        &rename,
        !wrap_rename.is_empty(),
        why.is_some(),
        (scan.as_ref(), &common_names),
    );
    let (ordinary_reads, late_reads) = bald_resolve_extract_types::expressions::split_reads(expressions);
    let reads = bald_resolve_script_opening::Reads::new(files, &ordinary_reads, ld_lld);
    let expression_names = if expressions.is_some() {
        expressions::seed(storage, name_hash_keys, &lazy, &mut file_seeds, &reads.ordinary)
    } else {
        Vec::new()
    };
    if lto.count != 0 && !ld_lld {
        for seed in &mut file_seeds[lto.start..lto.start + lto.count] {
            bald_resolve_extract_types::demand::plugin_references(&mut seed.demand_hits);
        }
    }
    let original_ir = if let Some(ir) = lto.ir {
        bald_resolve_extract_seeds::original::reopen(
            name_hash_keys,
            &lazy,
            files,
            &mut file_seeds,
            &ir.reload_undefined,
        );
        bald_resolve_extract_seeds::original::preserve_with_replays(
            name_hash_keys,
            &lazy,
            &mut file_seeds,
            &ir.definitions,
            &ir.weak_undefined,
            &ir.shared_definitions,
            (files, &ir.replayed_shared),
        )
    } else {
        Default::default()
    };
    if lto.count != 0 {
        let seed = &mut file_seeds[lto.start];
        let original_names = if ld_lld || lto.ir.is_some() { lto.undefined } else { &[] };
        let mut writer = seed.writer();
        for name in original_names {
            let name = rename(name.as_bytes()).unwrap_or(name.as_bytes());
            if let Some(target) = lazy.entry_by_name(name_hash_keys, name)
                && original_ir.get(&target.key()).is_none_or(|bits| bits & 5 == 0)
                && (ld_lld || files[lazy.pick(target, lto.start).index()].read_until() == u32::MAX)
            {
                writer.push(QueueEntry::reference_from(&lazy, target, lto.start), || {
                    storage.retain(name.to_vec()).as_slice()
                });
            }
        }
    }
    let group = (live.as_slice(), fixed.map(|r| (r, &wrap_rename)));
    let mut group_libraries = Libraries::select(par, name_hash_keys, files, &file_seeds, &lazy, group, &mut scan);
    if let Some(scan) = &mut scan {
        if let Some(boundary) = lto.library_rescan {
            scan.plugin_rescan(name_hash_keys, lto.start..lto.start + lto.count, lto.references, boundary);
        }
        let hits = file_seeds.iter_mut().map(|seed| std::mem::take(&mut seed.demand_hits));
        scan.absorb(hits, &live, !group_libraries.passes.is_empty());
    }
    held::rooted_ir_libraries(par, (name_hash_keys, files, Some(&lazy)), roots, &[], &live, &mut scan);
    let mut shadows = dso_shadows(
        name_hash_keys,
        &lazy,
        files,
        &file_seeds,
        (lto.start..lto.start + lto.count, lto.references),
        &rename,
    );
    if !shadows.plugin_inputs.is_empty() {
        held::defer_replaced_ir(par, (name_hash_keys, files, &file_seeds, &live), (&mut shadows, &lazy, &mut scan));
    }
    if !undefined.is_empty() || expressions.is_some_and(|plan| !plan.externs.is_empty() || !plan.reads.is_empty()) {
        shadows.original_ir = original_ir;
    } else {
        drop(original_ir);
    }
    shadows.first_read_libraries.extend(
        group_libraries
            .passes
            .iter()
            .enumerate()
            .filter_map(|(i, p)| (*p == Some(0) && file_seeds[i].as_needed).then_some(i)),
    );
    let conditional_providers = !ld_lld
        && expressions::seed_definitions(
            name_hash_keys,
            &lazy,
            &mut file_seeds,
            definitions,
            values,
            (undefined, expressions.map_or(&[], |plan| &plan.externs)),
            |key, position| shadows.regular_definition(key, position),
        );
    let mut codegen = CodegenSeeds::default();
    if !ld_lld && lto.count != 0 {
        for (offset, seed) in file_seeds[lto.start..lto.start + lto.count].iter_mut().enumerate() {
            let index = lto.start + offset;
            seed.take_references(|mut entry, name| {
                if !lto.library_rescan.map_or_else(
                    || shadows.hides(&entry, index, lazy.order(), false),
                    |_| shadows.hides_plugin_reference(&entry, lto.start + lto.count, lazy.order()),
                ) {
                    entry.after_provider = true;
                    codegen.queue.push(entry);
                    codegen.causes.push((name, WhyReferrer::File(FileId::from_usize_unchecked(index))));
                }
            });
        }
    }
    let mut resolved = resolve_lazy_members(
        par,
        files,
        MemberResolver {
            name_hash_keys,
            lazy_metadata: &lazy_metadata,
            lazy: &lazy,
            rename: &rename,
            has_wrap: !wrap_rename.is_empty(),
            shadows: &shadows,
        },
    );
    if !provisional && wrap_rename.is_empty() {
        resolved.publish(storage, lazy.name_key_bound(), &lazy_metadata);
    }
    let parsed_scheduled: Vec<AtomicBool> = (0..files.len()).map(|_| AtomicBool::new(false)).collect();
    let archive_bytes = files.iter().fold(0usize, |total, file| {
        total.saturating_add(match file.extraction_view() {
            ExtractionView::Summary { lazy: true, data, .. } => data.len(),
            ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => 0,
        })
    });
    let load_order = record_load_order || bald_resolve_load_order::needed(files, !ld_lld, lazy.order());
    // Definitions do not depend on the shadows, so every ordered walk shares them.
    let listed = std::cell::OnceCell::new();
    let link = Link {
        definitions: &listed,
        globs: globs.map(|(patterns, _)| patterns),
        wrap: if ld_lld { wrap } else { &[] },
        load_order,
        demand_live: None,
        memo: None,
        late_reads: &late_reads,
        storage,
        files,
        undefined,
        forced,
        excluded_libraries,
        rename: &rename,
        file_seeds: &file_seeds,
        script: bald_resolve_script_opening::Commands {
            definitions,
            values,
            externs: expressions.map_or(&[], |p| p.externs.as_slice()),
            reads: &reads.tracked,
            positions: expressions.map_or(&[], |p| p.openings.as_slice()),
        },
        codegen: &codegen,
        libcalls: lto.libcalls,
        shadows: &shadows,
        resolved: &resolved,
        scan: &scan,
        pre,
        parsed_scheduled: &parsed_scheduled,
        archive_bytes,
        on_parsed,
    };
    let mut why = why;
    let recorded = why.as_ref().map_or(0, |records| records.len());
    let known = Known {
        lld: ld_lld,
        groups: !group_libraries.passes.is_empty(),
        // An entry point can load an archive member after the last input.
        loads: load_order
            || !link.wrap.is_empty()
            || ld_lld && undefined.iter().any(|name| lazy.entry_by_name(name_hash_keys, name.as_bytes()).is_some()),
        forced: !forced.is_empty(),
        partitioned: lazy.is_partitioned(),
    };
    let stops = restarts::stops_early(globs.is_some(), restart_on_conflict, ld_lld && why.is_some());
    let conditional = ld_lld
        && file_seeds
            .iter()
            .any(|seed| !seed.ordered_dso.is_empty() || seed.as_needed && !seed.codegen_shadows.is_empty());
    let seeded_groups = std::cell::OnceCell::new();
    let library_groups = std::cell::RefCell::new((Vec::new(), std::cell::OnceCell::new()));
    let list_definitions = || {
        listed.get_or_init(|| {
            resolved.is_eager().then(|| {
                MemberLists::new(par, &lazy, files.len(), &|index: usize| match files[index].extraction_view() {
                    ExtractionView::Summary { syms, meta, lazy: true, .. } => {
                        Some((syms, meta, resolved.member(index)))
                    }
                    ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => None,
                })
            })
        })
    };
    let ordered_gnu = |libraries: &Libraries| {
        list_definitions();
        let mut chosen = if libraries.passes.is_empty() {
            Chosen::in_scan_order_seeded(
                par,
                name_hash_keys,
                files,
                &lazy,
                undefined,
                &rename,
                &file_seeds,
                &seeded_groups,
            )
        } else {
            let views = libraries.inputs(files);
            let mut seeded = library_groups.borrow_mut();
            if seeded.0 != libraries.passes {
                *seeded = (libraries.passes.clone(), std::cell::OnceCell::new());
            }
            Chosen::in_scan_order_seeded(par, name_hash_keys, &views, &lazy, undefined, &rename, &file_seeds, &seeded.1)
        };
        chosen.library_passes.clone_from(&libraries.passes);
        chosen.triggers = Some(Vec::new());
        chosen
    };
    let script = || {
        !reads.tracked.is_empty()
            // An expression still needs the first provider if another name loads a later one.
            || reads.ordinary.iter().any(|read| lazy.entry_by_name(name_hash_keys, read.name.as_bytes()).is_some())
            || !expressions.is_none_or(|p| p.externs.is_empty())
            || conditional_providers
    };
    let large = || EXTRACTION.ordered_gnu(live.iter().filter(|&&is_live| !is_live).count(), files.len());
    let mut chosen = if known.scans_first(script, large) {
        ordered_gnu(&group_libraries)
    } else {
        initial_choice(ld_lld, known.compact(stops, conditional))
    };
    if ld_lld && (load_order || globs.is_some() || why.is_some()) {
        chosen.lld_frontiers = Some((0..files.len()).collect());
    }
    let mut selected = extract(par, &link, &lazy, live, &mut chosen, why.as_deref_mut())?;
    let attempt = (par, &*lazy, recorded);
    if restarts::replays_lld(&chosen, ld_lld) {
        let frontiers = load_order || globs.is_some() || why.is_some();
        selected = again(attempt, &link, &mut Chosen::default(), why.as_deref_mut(), &|| {
            restarts::in_lld_order(frontiers.then(|| (0..files.len()).collect()))
        })?;
    }
    if restarts::replays_gnu(&chosen, ld_lld, || selected.order.is_sorted()) {
        selected = again(attempt, &link, &mut chosen, why.as_deref_mut(), &|| ordered_gnu(&group_libraries))?;
    }
    // Restore the original positions of members held back by a definition in a dropped library.
    if !ld_lld
        && (restarts::out_of_order(&chosen, || selected.order.is_sorted())
            || held::requires_replay(
                par,
                name_hash_keys,
                files,
                &file_seeds,
                &selected.live,
                !selected.order.is_sorted(),
                &mut scan.clone(),
            ))
    {
        let live = selected.live.clone();
        let replay = Link { demand_live: Some(&live), ..link };
        selected = again(attempt, &replay, &mut chosen, why.as_deref_mut(), &|| ordered_gnu(&group_libraries))?;
    }
    loop {
        let shown = group_libraries.passes.clone();
        if !group_libraries.update(par, name_hash_keys, files, &lazy, &selected.live, &chosen) {
            break;
        }
        let kept: Vec<_> =
            (0..shown.len()).filter(|&i| shown[i].is_none() && group_libraries.passes[i].is_some()).collect();
        if lto.count == 0
            && restarts::may_stand(&chosen, selected.order.is_sorted())
            && bald_resolve_group_libraries::selection_stands(
                (name_hash_keys, files, &file_seeds, &lazy),
                &kept,
                (&selected.live, &selected.order, chosen.triggers.as_deref()),
                |member| resolved.member(member),
            )
        {
            // The drain did not know their passes.
            if let Some(visits) = chosen.visits_mut() {
                for library in kept {
                    let pass = group_libraries.passes[library].unwrap_or(0);
                    visits[library] = visits[library].with_group_pass(pass);
                }
            }
            continue;
        }
        selected = again(attempt, &link, &mut chosen, why.as_deref_mut(), &|| ordered_gnu(&group_libraries))?;
        if restarts::out_of_order(&chosen, || selected.order.is_sorted()) {
            let live = selected.live.clone();
            let replay = Link { demand_live: Some(&live), ..link };
            selected = again(attempt, &replay, &mut chosen, why.as_deref_mut(), &|| ordered_gnu(&group_libraries))?;
        }
    }
    let activation = if ld_lld { None } else { activation::Activation::new(files, &file_seeds) };
    let pending_activation = activation.is_some();
    let conditional = pending_activation && metadata::conditional_definitions(&selected.live, &shadows);
    let later_reference = pending_activation
        && metadata::later_conditional_reference(
            files,
            &file_seeds,
            (&selected.live, &selected.order),
            &resolved,
            &shadows,
        );
    let mut retention_scan = None;
    if let Some(mut activation) = activation
        && (conditional || later_reference || lto.count != 0 && lto.library_rescan.is_some())
    {
        let mut activated = shadows.clone();
        // What the selection was last extracted with; only shadows added since can change it.
        let mut replayed = activated.clone();
        let mut activation_scan = scan.clone();
        let memo = std::cell::RefCell::new(Memo::default());
        if later_reference && !chosen.in_order() {
            selected = again(attempt, &link, &mut chosen, why.as_deref_mut(), &|| ordered_gnu(&group_libraries))?;
        }
        if !selected.load_at.is_empty() {
            activation.eager(par, name_hash_keys, &selected.live, &mut activation_scan);
            activation_scan = activation_scan.as_ref().map(|scan| scan.after_loads(&selected.load_at));
        }
        while activation.update(
            par,
            name_hash_keys,
            &selected.live,
            &mut activated,
            &mut activation_scan,
            (!group_libraries.passes.is_empty()).then_some(group_libraries.passes.as_slice()),
        ) {
            if !metadata::newly_shadowed(
                par,
                files,
                (&selected.order, chosen.triggers.as_deref()),
                &resolved,
                &lazy,
                (&replayed, &activated),
            ) {
                continue;
            }
            replayed = activated.clone();
            memo.borrow_mut().keep(
                par,
                &lazy,
                std::mem::take(&mut chosen),
                (&selected.live, &selected.order, &selected.load_at),
            );
            forget_attempt(par, &lazy, why.as_deref_mut(), recorded);
            let mut rebound = resolve_lazy_members(
                par,
                files,
                MemberResolver {
                    name_hash_keys,
                    lazy_metadata: &lazy_metadata,
                    lazy: &lazy,
                    rename: &rename,
                    has_wrap: !wrap_rename.is_empty(),
                    shadows: &activated,
                },
            );
            if !provisional && wrap_rename.is_empty() {
                rebound.publish(storage, lazy.name_key_bound(), &lazy_metadata);
            }
            memo.borrow_mut().compare_rows(par, &rebound);
            let live = selected.live.clone();
            let replay = Link {
                memo: Some(&memo),
                demand_live: Some(&live),
                shadows: &activated,
                resolved: &rebound,
                scan: &activation_scan,
                ..link
            };
            chosen = ordered_gnu(&group_libraries);
            selected = extract(par, &replay, &lazy, eager_inputs(files), &mut chosen, why.as_deref_mut())?;
            memo.borrow_mut().walked_rows(rebound);
            activation.reselected();
            activation_scan = activation_scan.as_ref().map(|scan| scan.after_loads(&selected.load_at));
        }
        if catalog.is_some() {
            retention_scan = activation_scan;
        }
    }
    if !ld_lld {
        loop {
            let proofs = chosen.map_walk.script_libraries().to_vec();
            let events = chosen.map_walk.script_retention(&lazy);
            let Some(actual) = held::script_replay(
                par,
                name_hash_keys,
                files,
                &proofs,
                &events,
                &selected.live,
                &scan,
                &selected.load_at,
            ) else {
                break;
            };
            let live = selected.live.clone();
            let replay = Link { demand_live: Some(&live), scan: &actual, ..link };
            selected = again(attempt, &replay, &mut chosen, why.as_deref_mut(), &|| ordered_gnu(&group_libraries))?;
        }
    }
    if !expression_names.is_empty() || ld_lld && why.is_some() {
        expressions::report_roots(&expression_names, why, recorded, chosen.lld_frontiers.as_deref());
    }
    if provisional && !ld_lld {
        let mut actual = held::script_scan(&scan, &selected.live, &selected.load_at);
        held::retain_libraries(par, name_hash_keys, files, values, &mut selected.live, &mut actual);
    }
    let mut unneeded = std::mem::take(&mut chosen.followed);
    if ld_lld || provisional || lto.count != 0 {
        unneeded.clear();
    }
    let ended = (&selected.live[..], &selected.load_at[..], &chosen);
    group_libraries.drop_needed(par, name_hash_keys, files, &lazy, ended, &scan, &mut unneeded);
    if let Some(catalog) = catalog {
        *catalog = retention_scan.or(scan).map(DemandScan::into_catalog);
    }
    Ok((selected, unneeded))
}
struct Link<'a, 'link, 'table, T, R> {
    definitions: &'a std::cell::OnceCell<Option<MemberLists<'table>>>,
    globs: Option<&'a [String]>,
    load_order: bool,
    late_reads: &'a [bald_script_name::Name],
    wrap: &'a [String],
    demand_live: Option<&'a [bool]>,
    /// The last walk, where this may repeat it.
    memo: Option<&'a std::cell::RefCell<Memo<'link, 'table>>>,
    storage: &'link bald_input_storage::LinkStorage,
    files: &'a [T],
    undefined: &'a [bald_script_name::Name],
    forced: &'a [bald_script_name::Name],
    excluded_libraries: &'a [String],
    rename: &'a R,
    file_seeds: &'a [FileSeed<'link, 'table>],
    script: bald_resolve_script_opening::Commands<'a>,
    codegen: &'a CodegenSeeds<'link, 'table>,
    libcalls: &'a [bald_script_name::Name],
    shadows: &'a DsoShadows,
    resolved: &'a ResolvedMembers<'a, 'link, 'table>,
    scan: &'a Option<DemandScan>,
    pre: Option<&'a PreParsed<'link>>,
    parsed_scheduled: &'a [AtomicBool],
    archive_bytes: usize,
    on_parsed: Option<&'a crate::OnParsed<'a, 'link>>,
}
/// Forget the last attempt, and select from the inputs alone in the order that `order` then gives.
fn again<'link, 'table, T: ExtractionInput<'link>, R: Fn(&[u8]) -> Option<&'link [u8]> + Sync>(
    (par, lazy, recorded): (&bald_par::Par, &'table LazyTable, usize),
    link: &Link<'_, 'link, 'table, T, R>,
    chosen: &mut Chosen<'link>,
    mut why: Option<&mut Vec<WhyExtract<'link>>>,
    order: &dyn Fn() -> Chosen<'link>,
) -> Result<Selection> {
    forget_attempt(par, lazy, why.as_deref_mut(), recorded);
    *chosen = order();
    extract(par, link, lazy, eager_inputs(link.files), chosen, why)
}
fn extract<'link, 'table, T, R>(
    par: &bald_par::Par,
    link: &Link<'_, 'link, 'table, T, R>,
    lazy: &'table LazyTable,
    live: Vec<bool>,
    chosen: &mut Chosen<'link>,
    mut why: Option<&mut Vec<WhyExtract<'link>>>,
) -> Result<Selection>
where
    T: ExtractionInput<'link>,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
{
    let &Link {
        definitions,
        mut globs,
        load_order,
        demand_live,
        memo,
        late_reads,
        wrap,
        storage,
        files,
        undefined,
        forced,
        excluded_libraries,
        rename,
        file_seeds,
        script,
        codegen,
        libcalls,
        shadows,
        resolved,
        scan,
        pre,
        parsed_scheduled,
        archive_bytes,
        on_parsed,
    } = link;
    let name_hash_keys = storage.name_hash().keys();
    chosen.lld_omit_member_causes = why.is_none();
    let want_why = why.is_some() || chosen.in_order() || chosen.lld_order();
    let mut worklist = Worklist {
        lazy,
        read_definitions: Vec::new(),
        queue: Vec::with_capacity(bald_resolve_extract_worklist::queue_bound(files)),
        causes: Vec::new(),
        live,
        order: Vec::new(),
        drawing: Vec::new(),
    };
    seed_command_line(storage, name_hash_keys, (undefined, forced), want_why, &mut worklist);
    let command_line_seeds = worklist.queue.len();
    chosen.map_walk.strong_roots(name_hash_keys, lazy, &worklist.queue);
    let mut scan = (*scan).clone();
    let source = demand_live.unwrap_or(&worklist.live);
    held::command_ir_roots(
        par,
        (name_hash_keys, files, file_seeds, source),
        (shadows, &scan),
        (lazy, &mut worklist.queue),
    );
    let keep = held::at_read(par, name_hash_keys, files, source, &mut scan);
    chosen.map_walk.script_providers(name_hash_keys, files, lazy, rename, script, undefined.iter().chain(forced), keep);
    bald_resolve_extract_worklist::seed_definitions(chosen, file_seeds, shadows);
    chosen.shared_commons.configure(name_hash_keys, files, lazy, excluded_libraries);
    chosen.shared_commons.date(&chosen.library_passes);
    for (key, input, regular) in shadows.grouped(lazy.order()) {
        chosen.note_group_shadow(key, input, regular);
    }
    apply_definitions(par, file_seeds);
    let mut held = hold_as_needed_libraries((shadows, lazy), file_seeds);
    let holdable: Vec<usize> = held.iter().map(|library| library.library).collect();
    if let Some(live) = demand_live {
        held::defer_unneeded(par, name_hash_keys, files, live, &mut scan, &mut held);
    }
    let mut conditional = if !chosen.lld_order() && shadows.has_conditional() {
        let keys = (par, name_hash_keys);
        bald_resolve_extract_worklist::conditional::References::new(keys, files, file_seeds, shadows, lazy, &scan)
    } else {
        None
    };
    if chosen.lld_order() {
        worklist.read_definitions = read_definitions(lazy, file_seeds);
    }
    if file_seeds.iter().any(|seed| !seed.deferred_commons.is_empty()) {
        if !chosen.in_order() && !chosen.lld_order() {
            chosen.contest();
        }
        for (file, seed) in file_seeds.iter().enumerate() {
            worklist.read_definitions.extend(seed.deferred_commons.iter().map(|common| common.read_at(file)));
        }
        worklist.read_definitions.sort_unstable_by_key(bald_resolve_extract_queue::ReadDefinition::point);
    }
    let deferred_commons: Vec<_> = (file_seeds.iter()).flat_map(|file| file.deferred_commons.iter().copied()).collect();
    let Worklist { queue, causes, .. } = &mut worklist;
    queue_file_seeds(par, file_seeds, shadows, &chosen.shared_commons, lazy, want_why, &held, queue, causes);
    if !chosen.lld_order() {
        drop_defined_command_line_seeds((file_seeds, shadows), &mut worklist, command_line_seeds, want_why);
    }
    held::queue_script_seeds(
        par,
        storage,
        (name_hash_keys, files, file_seeds, shadows, &scan),
        (lazy, demand_live.unwrap_or(&worklist.live)),
        chosen,
        want_why,
        (&mut worklist.queue, &mut worklist.causes),
    );
    if !chosen.in_order() {
        for common in &deferred_commons {
            common.apply();
        }
    }
    if let Some(references) = conditional.as_mut().filter(|_| demand_live.is_some() && script.definitions.is_empty()) {
        references.release(par, name_hash_keys, files, want_why, &mut worklist, demand_live);
    }
    if chosen.library_passes.iter().flatten().any(|&pass| pass != 0) {
        let by_pass = held::Release::KnownPasses;
        let inputs = (name_hash_keys, files, shadows);
        held::release(par, inputs, (want_why, by_pass), &mut held, &mut scan, &mut worklist, chosen, rename);
    }
    let mut codegen_pending = !codegen.queue.is_empty();
    let mut libcalls = libcalls.iter();
    let mut late_reads = Some(late_reads);
    let mut real_roots = bald_resolve_extract_wrap::RealRoots::default();
    let mut scripts = expressions::globs::Scripts::defer(globs.is_some(), &mut worklist.queue, &mut worklist.causes);
    let mut resumed = memo.is_some_and(|memo| {
        // Releasing a library in a group dates its visit and notes its
        // symbols: before the walk for a known later pass, or after a round.
        let known = chosen.library_passes.iter().flatten().any(|&pass| pass != 0);
        let grouped = !chosen.library_passes.is_empty() || chosen.group_passes.active();
        let passes = known || !held.is_empty() && grouped;
        let repeatable = chosen.in_order() && !passes && !chosen.map_walk.has_script() && globs.is_none();
        memo.borrow_mut().resume(par, &mut worklist, chosen, repeatable && why.is_none())
    });
    let mut rounds = 0;
    loop {
        rounds += 1;
        if !std::mem::take(&mut resumed) {
            drain_with_pipeline(
                par,
                storage,
                files,
                resolved,
                rename,
                want_why,
                Pipeline {
                    pre,
                    parsed_scheduled,
                    archive_bytes,
                    on_parsed,
                    why: why.as_deref_mut(),
                    chosen: &mut *chosen,
                    definitions: definitions.get().and_then(Option::as_ref),
                },
                &mut worklist,
            )?;
        }
        let released = if chosen.needs_restart() {
            false
        } else {
            worklist.queue.clear();
            worklist.causes.clear();
            let events = chosen.map_walk.script_retention(lazy);
            if let Some(scan) = &mut scan {
                scan.script_events(name_hash_keys, &events);
            }
            if let Some(references) = &mut conditional {
                references.script_events(name_hash_keys, &events);
            }
            let needed = held::release(
                par,
                (name_hash_keys, files, shadows),
                (want_why, held::Release::Demanded),
                &mut held,
                &mut scan,
                &mut worklist,
                chosen,
                rename,
            );
            let (undropped, missed) = conditional.as_mut().map_or((false, false), |references| {
                references.release(par, name_hash_keys, files, want_why, &mut worklist, demand_live)
            });
            chosen.released_late |= undropped;
            chosen.missed_late |= missed;
            chosen.released_needed |= needed;
            undropped || needed
        };
        if !chosen.needs_restart() && !released && {
            expressions::globs::stage(
                par,
                storage,
                name_hash_keys,
                files,
                &mut globs,
                &mut scripts,
                (&worklist.live, &worklist.order, chosen.lld_frontiers.as_deref()),
                (lazy, &mut worklist.queue, &mut worklist.causes),
                wrap,
                want_why,
            )
        } {
            continue;
        }
        if !chosen.needs_restart() && !released && codegen_pending {
            codegen_pending = false;
            worklist.queue.clear();
            worklist.causes.clear();
            for (index, &entry) in codegen.queue.iter().enumerate() {
                if keeps_seed(lazy, &entry) {
                    worklist.queue.push(entry);
                    if want_why {
                        worklist
                            .causes
                            .push(codegen.causes.get(index).copied().unwrap_or((&[], WhyReferrer::CommandLine)));
                    }
                }
            }
            continue;
        }
        if !chosen.needs_restart()
            && !released
            && bald_resolve_extract_worklist::libcalls::seed_next(
                storage,
                name_hash_keys,
                &mut libcalls,
                want_why,
                &mut worklist,
            )
        {
            continue;
        }
        if !chosen.needs_restart() && !released && !wrap.is_empty() {
            let mut roots = real_roots.wrappers(par, undefined, files, &worklist.live, wrap, |name| {
                lazy.entry_by_name(name_hash_keys, name).is_some()
            });
            roots.extend(real_roots.demand(par, files, &worklist.live, wrap));
            if let Some(late_reads) = late_reads.take() {
                roots.extend(bald_resolve_extract_wrap::unresolved_roots(files, &worklist.live, late_reads));
            }
            seed_late(storage, name_hash_keys, &roots, want_why, &mut worklist);
            if !worklist.queue.is_empty() {
                continue;
            }
        }
        if restarts::ends(chosen, released) {
            if let Some(memo) = memo {
                memo.borrow_mut().ended(rounds);
            }
            let released = conditional.iter().flat_map(|references| &references.followed);
            bald_resolve_extract_worklist::note_followed(chosen, holdable, &held, released, &mut worklist.drawing);
            chosen.reorder_weaks(lazy.order(), &mut worklist.order);
            let load_order = if load_order {
                Some(bald_resolve_load_order::ranks(
                    &worklist.live,
                    &worklist.order,
                    chosen.visits(),
                    chosen.lld_frontiers.as_deref(),
                )?)
            } else {
                None
            };
            return Ok(Selection {
                script_undefined: chosen.map_walk.finish_script(lazy),
                script_provided: chosen.map_walk.script_provided(),
                script_definitions: chosen.map_walk.script_definitions(),
                live: worklist.live,
                load_order,
                order: worklist.order,
                load_at: std::mem::take(&mut chosen.load_at),
            });
        }
    }
}
