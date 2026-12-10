use anyhow::{Context, Result};
use bald_archive_extract as archive_extract;
use bald_coff as coff;
use bald_coff_archive as coff_archive;
use rayon::prelude::*;
use std::borrow::Cow;
use std::sync::Arc;

use bald_pe_driver_lto::lto;
use bald_pe_extract_scan::command_line;
use bald_pe_extract_types::{
    ArchiveSymbols, ExportRoots, ExtractionCache, ParsedCoff, PlannedSymbols, cached_archive_symbols,
    cached_archive_symbols_all,
};
use bald_pe_selection_facts::replay;
mod export_roots;
use bald_pe_extract_scan::providers as gnu;
pub struct Input<'ctx, 'lto, 'a> {
    pub paths: &'ctx [std::path::PathBuf],
    pub datas: &'ctx [&'a [u8]],
    pub entry: &'ctx str,
    pub exports: ExportRoots<'ctx>,
    pub objects: Vec<ParsedCoff<'a>>,
    pub cache: &'ctx mut ExtractionCache<'a>,
    pub lto: &'ctx mut lto::Lto<'lto, 'a>,
    pub phase: &'ctx mut dyn FnMut(&str),
    /// Each default library's input slot and the object that requested it.
    pub requesters: &'ctx [(usize, String)],
    /// lld-link mode's library indexes, kept across default-library rounds.
    pub library_indexes: &'ctx mut rustc_hash::FxHashMap<usize, bald_pe_library_index::LibraryIndex>,
    /// `/FORCE:MULTIPLE`: lld-link accepts a duplicate, so no fetch is banned.
    pub force_multiple: bool,
    /// Set to a GNU walk's end state, to continue with auto-import's object,
    /// and to an lld-link walk's checkpoint, for the next round to resume.
    pub resume: (&'ctx mut Option<Box<bald_pe_extract_resume::Snapshot<'a>>>, &'ctx mut Option<LldResume<'a>>),
}
type LldResume<'a> = Box<bald_pe_extract_queue::Resume<'a>>;
pub fn extract<'a>(input: Input<'_, '_, 'a>) -> Result<(Vec<ParsedCoff<'a>>, Vec<coff_archive::ShortImport>)> {
    let Input {
        paths,
        datas,
        entry,
        exports,
        mut objects,
        cache,
        lto,
        phase,
        requesters,
        library_indexes,
        force_multiple,
        resume: (resume, lld_resume),
    } = input;
    let ExtractionCache {
        names,
        scan_groups,
        gnu_member_events,
        gnu_export_slots,
        eager_imports,
        optional_roots,
        optional_gc_roots,
        retained_native_members,
        script_defined,
        object_slots,
        definers: ar_index,
        definer_ranks,
        archives,
        symbols: symbol_cache,
        objects: cached_objects,
        rewrite_member,
        missing_definers,
        pending_export_mangles,
        active_alias_targets,
        aliases,
        provider_candidates,
        import_aliases,
        replay: recorded_members,
        ..
    } = cache;
    active_alias_targets.clear();
    let mut imports = eager_imports.clone();
    // The public and `__imp_` name IDs of each selected import.
    let mut import_ids: Vec<(usize, usize)> = imports
        .iter()
        .map(|import| {
            let slot = names.intern_owned([b"__imp_".as_slice(), import.name.as_slice()].concat());
            let public = if import.import_type == coff_archive::IMPORT_TYPE_DATA {
                slot
            } else {
                names.intern(import.name.as_slice())
            };
            (public, slot)
        })
        .collect();
    // Cache compact symbol IDs once per object. Repeated reachability rounds
    // must not clone and rehash every long C++ name in the corpus.
    let keyed: Vec<_> =
        objects.iter().zip(object_slots.iter()).map(|(object, &slot)| (object.as_ref(), (slot, u64::MAX))).collect();
    let mut summaries = cached_archive_symbols_all(&keyed, names, symbol_cache, exports.gnu);
    let eager_count = summaries.len();
    let slots: Cow<'_, [usize]> = if retained_native_members.is_empty() {
        Cow::Borrowed(object_slots)
    } else {
        let mut slots = object_slots.clone();
        for (loc, object) in retained_native_members.iter() {
            cached_objects.insert(*loc, object.clone());
            summaries.push(cached_archive_symbols(object, *loc, names, symbol_cache, exports.gnu));
            slots.push(loc.0);
            objects.push(object.clone());
        }
        Cow::Owned(slots)
    };
    // Generated definitions and alias references (LTO output, `<...>`
    // inputs such as GNU `<auto-import>`) stand for the command line that
    // caused them, so they reach members as a command-line reference would.
    let definition_slots: Vec<usize> = (slots.iter())
        .map(|&slot| {
            let generated =
                lto.is_generated(datas[slot]) || paths[slot].as_os_str().as_encoded_bytes().starts_with(b"<");
            if generated { 0 } else { slot }
        })
        .collect();
    // GNU ld treats a weak external as no definition and pulls a member that
    // defines the name; only lld-link lets the alias keep the member out.
    let weak_defined = if !exports.gnu {
        bald_pe_extract_types::aliases::weak_definitions(
            &objects,
            &summaries,
            &definition_slots,
            &slots,
            ar_index,
            names,
        )
    } else {
        Vec::new()
    };
    phase("pe-archive-names");
    // A command-line local export is the same liveness root as an embedded
    // `.drectve` export. Forwarders name another DLL and therefore pull no
    // local member.
    *pending_export_mangles = false;
    let mut command_exports: Option<Vec<(usize, Cow<'_, [u8]>)>> = Some(
        exports
            .requests
            .iter()
            .filter_map(bald_pe_extract_types::explicit_local_export_target)
            .map(|name| (names.intern(name), Cow::Borrowed(name)))
            .collect(),
    );
    let mut export_roots = if exports.gnu { command_exports.take().unwrap() } else { Vec::new() };
    // `/ALTERNATENAME:from=to` is a weak fallback, not an eager reference to
    // `to`: first give `from` every chance to resolve normally. Only after the
    // ordinary archive fixpoint stalls do unresolved roots activate their
    // alternate targets. A pulled target can bring in more directives, and
    // aliases can chain, so alternate roots themselves form an outer fixpoint.
    let mut alternate_roots = export_roots::Ordered::default();
    let mut pending_optional = (!optional_roots.is_empty())
        .then(|| optional_roots.iter().map(|name| (names.intern(name), name)).collect::<Vec<_>>());
    let mut optional: Vec<usize> = Vec::new();
    let mut export_scanned = 0;
    let mut decorated_roots = export_roots::Ordered::default();
    // A corrupt archive index can claim a name a member does not define:
    // remember location and claim across rounds, or it is appended again.
    let mut loaded_archive_members: rustc_hash::FxHashSet<(usize, u64)> =
        imports.iter().map(|import| import.member).chain(retained_native_members.iter().map(|(loc, _)| *loc)).collect();
    let mut archive_claims: rustc_hash::FxHashSet<usize> = Default::default();
    let mut previous_state: Option<archive_extract::IdState> = None;
    // Fetches lld-link mode leaves out where lld-link would report a duplicate.
    let mut banned: rustc_hash::FxHashSet<((usize, u64), usize)> = Default::default();
    let mut banned_more = false;
    // lld-link mode replays its task queue each pass: each loaded member's
    // symbols and the libraries it queues, by location.
    let queued_by =
        |name: &str| -> Vec<usize> { requesters.iter().filter(|(_, by)| by == name).map(|&(slot, _)| slot).collect() };
    let deferred_libraries: Vec<usize> = (requesters.iter())
        .filter(|(_, by)| by == "<command line>" || by == "/INFERASANLIBS")
        .map(|&(slot, _)| slot)
        .collect();
    // The libraries read, by lowercase file name, to tell a member that names
    // another (which a later round adds) as lld-link mode walks.
    let read: rustc_hash::FxHashSet<Vec<u8>> = (archives.keys().filter_map(|&slot| paths[slot].file_name()))
        .map(|name| name.as_encoded_bytes().to_ascii_lowercase())
        .collect();
    let parsed = |object: &ParsedCoff<'a>,
                  symbols: &Arc<ArchiveSymbols>,
                  names: &mut bald_pe_extract_types::names::ArchiveNames<'a>| {
        bald_pe_extract_queue::Parsed {
            symbols: symbols.clone(),
            libraries: queued_by(&object.name),
            alternates: bald_pe_extract_queue::alternates(object, symbols, |name| names.intern(name)),
            requests_unloaded: !exports.gnu
                && (object.directive_values(bald_coff_directive_option::DirectiveOption::DefaultLib))
                    .any(|name| !read.contains(&bald_pe_extract_queue::library_file_name(name))),
        }
    };
    let mut replay: rustc_hash::FxHashMap<(usize, u64), Arc<bald_pe_extract_queue::Parsed>> = Default::default();
    for (index, (loc, object)) in retained_native_members.iter().enumerate() {
        replay.insert(*loc, Arc::new(parsed(object, &summaries[eager_count + index], names)));
    }
    let fresh: std::cell::RefCell<Option<bald_pe_extract_queue::Parsed>> = Default::default();
    // Each object's member location, and the last pass's selection: a pass
    // replays the queue, so its members, not every pass's, are the result.
    let mut object_locs: Vec<Option<(usize, u64)>> = vec![None; objects.len()];
    for (index, (loc, _)) in retained_native_members.iter().enumerate() {
        object_locs[eager_count + index] = Some(*loc);
    }
    let mut selection: Option<Vec<(usize, u64)>> = None;
    let keep_out: rustc_hash::FxHashSet<usize> =
        (weak_defined.iter().copied()).chain(import_ids.iter().flat_map(|&(public, slot)| [public, slot])).collect();
    let mut gnu = exports
        .gnu
        .then(|| {
            let candidates = gnu::Providers::cached_candidates(provider_candidates, archives, ar_index);
            gnu::Providers::new(paths, scan_groups, candidates, names, &summaries[..eager_count], &definition_slots)
        })
        .transpose()?;
    if let Some(gnu) = &mut gnu {
        if exports.auto_import {
            let aliases = gnu::Providers::cached_aliases(import_aliases, names, archives);
            gnu.auto_imports(aliases, ar_index);
        }
        gnu.restore_events(gnu_member_events);
        for (index, (loc, object)) in retained_native_members.iter().enumerate() {
            let arrival = gnu.key(loc.0, object.origin.load_order()).0;
            gnu.references_at(&summaries[eager_count + index], loc.0, arrival);
        }
    }
    let gnu_exports =
        if let Some(g) = &gnu {
            let ids = export_roots::gnu(
                &export_roots,
                exports,
                names,
                ar_index,
                &objects,
                &summaries,
                (missing_definers, pending_export_mangles),
            );
            let entry = names.intern(entry.as_bytes());
            g.reference_at(entry, 0);
            ids.into_iter()
                .zip(
                    exports.requests.iter().enumerate().filter_map(|(i, request)| {
                        bald_pe_extract_types::explicit_local_export_target(request).map(|_| i)
                    }),
                )
                .map(|(id, position)| {
                    let event = g.event(gnu_export_slots.get(position).copied().unwrap_or(0));
                    g.reference_at(id, event);
                    (event, id, false)
                })
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
    // The command-line roots read only the names the eager objects reference.
    let initial_definers = gnu.as_ref().map(|g| {
        let mut definers = vec![None; ar_index.len()];
        for &id in summaries[..eager_count].iter().flat_map(|s| &s.undefined) {
            if let Some(definer) = definers.get_mut(id)
                && definer.is_none()
            {
                *definer = g.resolve(id, ar_index);
            }
        }
        definers
    });
    let command_line_roots = command_line::roots(
        command_line::Inputs {
            summaries: &summaries[..eager_count],
            slots: object_slots,
            definition_slots: &definition_slots,
            definers: initial_definers.as_deref().unwrap_or(ar_index),
            ranks: definer_ranks,
            archives,
            symbol_count: names.symbol_count(),
            by_name: !exports.gnu,
        },
        |id| keep_out.contains(&id),
    );
    // Members already considered for speculative parsing.
    let mut speculated: rustc_hash::FxHashSet<(usize, u64)> = Default::default();
    // Thin members are files of their own: read them ahead in parallel too,
    // unless --verbose reports opens as they happen. A read ahead defers its
    // dependency notes until the member is loaded, so reports list only
    // selected members, in selection order (cache notes are sorted when
    // stored).
    let context = lto.input_context();
    let thin_ahead = !context.verbose();
    let mut runtime_checked = exports.gnu;
    let mut runtime_roots = Vec::new();
    let simple = exports.auto_import && retained_native_members.is_empty() && rewrite_member.is_none();
    let mut loads =
        (gnu.is_some() && simple && pending_optional.is_none()).then(bald_pe_extract_resume::Loads::default);
    let (mut passes, mut end_state) = (0, None);
    loop {
        passes += 1;
        if !runtime_checked
            && lto.has_ir()
            && let Some(roots) = bald_pe_extract_queue::runtime::roots(paths, archives, names, ar_index, lto, &objects)?
        {
            runtime_checked = true;
            runtime_roots = roots;
        }
        let mut eager = bald_archive_providers::Symbols::default();
        // A selected short-import member defines both its public spelling and
        // the `__imp_` IAT spelling for subsequent fixpoint rounds.
        for &(public, indirect) in &import_ids {
            eager.defined.extend([public, indirect]);
        }
        eager.defined.extend(archive_claims.iter().cloned());
        eager.defined.extend(weak_defined.iter().copied());
        eager.defined.extend(script_defined.iter().map(|name| names.intern(name)));
        // The entry is a root even if no object references it (test frameworks
        // routinely ship main in a static library).
        eager.undefined.push(names.intern(entry.as_bytes()));
        eager.undefined.push(names.intern(if exports.i386 { b"__load_config_used" } else { b"_load_config_used" }));
        eager.undefined.extend(decorated_roots.ordered.iter().copied());
        if !exports.gnu {
            eager.undefined.extend(alternate_roots.ordered.iter().copied());
        }
        eager.undefined.extend(runtime_roots.iter().copied());

        // Continue the completed graph instead of rebuilding every loaded member's
        // definitions and references. A malformed index can lie about
        // definitions, so it keeps the full restart.
        let previous = previous_state.take().filter(|state| state.can_extend());
        let initial = if previous.is_some() { Vec::new() } else { summaries.clone() };
        // GNU's walk replays the command line's queue, then the members
        // selected so far; continuation has nothing new to replay.
        let command_line = if initial.len() >= eager_count { &command_line_roots[..] } else { &[][..] };
        let state = match previous {
            Some(state) => state,
            None => archive_extract::IdState::new(names.symbol_count())?,
        };
        let gnu_reads = gnu.as_ref().map(|g| {
            let timed: Vec<_> = gnu_exports
                .iter()
                .copied()
                .chain(alternate_roots.ordered.iter().map(|&id| (g.reference(id), id, false)))
                .collect();
            bald_pe_extract_scan::events::Reads::new(
                g,
                &initial,
                (&slots, &objects, &definition_slots, eager_count),
                &eager,
                command_line,
                &timed,
            )
        });
        let definer = |id| {
            let member = gnu.as_ref().map_or_else(|| ar_index.get(id).copied().flatten(), |g| g.resolve(id, ar_index));
            if member.is_none() {
                missing_definers.insert(id);
            }
            member
        };
        let queue_inputs = (!exports.gnu).then(|| {
            let known = &*names;
            bald_pe_library_index::index_libraries(archives, library_indexes, exports.i386, |name| known.lookup(name));
            // lld-link roots the delay-load helper with the entry point, after
            // reading the inputs, not with the command line's /INCLUDEs.
            let helper = names.lookup(if exports.i386 { b"___delayLoadHelper2@8" } else { b"__delayLoadHelper2" });
            let mut helper_root = None;
            let eager_parsed: Vec<_> = (objects[..eager_count].iter().zip(&summaries[..eager_count]))
                .map(|(object, symbols)| {
                    let mut parsed = parsed(object, symbols, names);
                    parsed.libraries.retain(|slot| !deferred_libraries.contains(slot));
                    if object.name == "<command line>" && helper.is_some_and(|h| symbols.undefined.contains(&h)) {
                        let mut symbols = (**symbols).clone();
                        symbols.undefined.retain(|&id| Some(id) != helper);
                        (parsed.symbols, helper_root) = (Arc::new(symbols), helper);
                    }
                    parsed
                })
                .collect();
            // LTO output stands in for bitcode read in place, so it defines
            // nothing ahead; weak names apply only where they are read.
            let lto_output: Vec<bool> = (0..eager_count).map(|i| lto.is_generated(datas[slots[i]])).collect();
            let weak: rustc_hash::FxHashSet<usize> = (0..eager_count)
                .filter(|&i| lto_output[i])
                .flat_map(|i| summaries[i].weak_ids.get().into_iter().flatten().copied())
                .chain(weak_defined.iter().copied())
                .collect();
            let defined: Vec<usize> = (eager.defined.iter().copied())
                .filter(|id| !archive_claims.contains(id) && !weak.contains(id))
                .collect();
            // The queue references fallbacks and optional roots at lld-link's points.
            let queued: rustc_hash::FxHashSet<usize> =
                aliases.alternates().iter().filter_map(|(_, to)| names.lookup(to)).chain(optional.clone()).collect();
            let stage_two: Vec<usize> = (eager.undefined.iter().copied())
                .filter(|id| !(alternate_roots.ordered.contains(id) && queued.contains(id)))
                .chain(helper_root)
                .collect();
            (names.symbol_count(), eager_parsed, defined, stage_two, lto_output)
        });
        // The last round's checkpoint, where its loads are still this round's.
        let (walk_base, import_base) = (objects.len(), imports.len());
        let first =
            passes == 1 && !exports.gnu && !lto.has_ir() && rewrite_member.is_none() && !bald_env::pe_resume_disabled();
        let lld_from = lld_resume.take_if(|_| first).filter(|resume| {
            let eager = |by: &str| objects[..eager_count].iter().any(|object| object.name == by);
            let added = requesters.get(resume.loaded.requesters..).unwrap_or_default().iter();
            (resume.loaded.base, resume.loaded.import_base) == (walk_base, import_base)
                && resume.usable(|loc| cached_objects.contains_key(&loc), added.map(|(_, by)| by.as_str()), eager)
        });
        let lld_from = lld_from.map(|resume| {
            let bald_pe_extract_queue::Resume { checkpoint, loaded } = *resume;
            let kept = ((&mut objects, &mut summaries, &mut object_locs), (&mut imports, &mut import_ids));
            (archive_claims, loaded_archive_members, replay) = loaded.restore(kept);
            let entry = Arc::new(parsed(objects.last().expect("a loaded member"), summaries.last().unwrap(), names));
            replay.insert(checkpoint.member(), entry.clone());
            (checkpoint, entry)
        });
        let taken = std::cell::RefCell::new(None);
        let recorded =
            recorded_members.as_deref().filter(|_| !exports.gnu && !lto.has_ir() && rewrite_member.is_none());
        let load = |loc: (usize, u64), reason: &usize, frontier: &archive_extract::Frontier<'_>| {
            archive_claims.insert(*reason);
            if !loaded_archive_members.insert(loc) {
                return Ok(Arc::new(ArchiveSymbols { defined: vec![*reason], ..Default::default() }));
            }
            if let Some(loads) = &mut loads {
                let import = matches!(archives[&loc.0].member(loc.1), Some(coff_archive::Member::Import(_)));
                loads.load(loc, *reason, frontier, import);
            }
            if rayon::current_num_threads() > 1
                && !cached_objects.contains_key(&loc)
                && archives.get(&loc.0).and_then(|archive| archive.member(loc.1)).is_some_and(|member| {
                    matches!(member, coff_archive::Member::Coff(_))
                        || thin_ahead && matches!(member, coff_archive::Member::Thin(_))
                })
                && speculated.insert(loc)
            {
                let seeds =
                    std::iter::once(loc).chain(frontier.pending().filter_map(|id| ar_index.get(id).copied().flatten()));
                let mut level: Vec<_> = seeds.filter(|&key| key == loc || speculated.insert(key)).collect();
                // Parse, level by level and in parallel, what selection
                // can reach from here: members the pending names pull,
                // then members their references pull, skipping names
                // already defined. Selection, symbol interning and
                // directive order remain serial. Errors in speculative
                // members are ignored here; a selected malformed member
                // is parsed normally below and reports the diagnostic.
                let known = &*names;
                let loaded = &loaded_archive_members;
                while !level.is_empty() {
                    let parsed: Vec<_> = level
                        .par_iter()
                        .filter(|&&key| !cached_objects.contains_key(&key))
                        .filter_map(|&key| {
                            let (name, bytes, thin) =
                                speculative_member(archives, paths, key, thin_ahead, context, *rewrite_member)?;
                            // A recorded member replays its facts instead.
                            let replayable = recorded.filter(|_| thin.is_none() && !archives[&key.0].lazy_object);
                            let link = (&*archives, paths);
                            let (object, planned) =
                                match replay::prepare(replayable, link, key, name.clone(), bytes).ok()? {
                                    Some(replay::Prepared { object, plan, ids, weak }) => {
                                        (object, PlannedSymbols::from_plan(plan, weak, ids, known))
                                    }
                                    None => {
                                        let mut object = coff::CoffObject::parse(name, bytes).ok()?;
                                        if exports.gnu {
                                            object.retain_gnu_directives();
                                        }
                                        let planned = PlannedSymbols::new(&object, known, exports.gnu);
                                        (object, planned)
                                    }
                                };
                            let mut next: Vec<_> = planned
                                .known_references()
                                .filter(|&id| !frontier.is_defined(id))
                                .filter_map(|id| ar_index.get(id).copied().flatten())
                                .filter(|member| !loaded.contains(member))
                                .collect();
                            next.sort_unstable();
                            next.dedup();
                            Some((key, Arc::new(object), planned, next, thin))
                        })
                        .collect();
                    level.clear();
                    for (key, object, planned, next, thin) in parsed {
                        if let Some((path, raw, deferred)) = thin {
                            lto.adopt_thin(path, raw, deferred);
                        }
                        cached_objects.insert(key, object);
                        symbol_cache.planned.insert(key, planned);
                        level.extend(next.into_iter().filter(|&key| speculated.insert(key)));
                    }
                }
            }
            let member = archives[&loc.0].member(loc.1);
            let (bytes, thin_path) = match member {
                Some(coff_archive::Member::Coff(bytes)) => (bytes, None),
                Some(coff_archive::Member::Import(bytes)) => {
                    // Import libraries take part in the same lazy, ordered
                    // archive resolution as object members, so the first
                    // archive's index picks the DLL when two import
                    // libraries export the same name.
                    let mut import = coff_archive::parse_short_import(bytes)?;
                    import.library = bald_input_file_name::of_path(&paths[loc.0]).into_owned();
                    import.member = (loc.0, loc.1);
                    let public = names.intern(import.name.as_slice());
                    let indirect = names.intern_owned([b"__imp_".as_slice(), import.name.as_slice()].concat());
                    imports.push(import);
                    import_ids.push((public, indirect));
                    return Ok(Arc::new(ArchiveSymbols {
                        defined: vec![*reason, public, indirect],
                        ..Default::default()
                    }));
                }
                // Each default-library round selects the same members again:
                // a parsed one read before needs neither its path nor bytes.
                Some(coff_archive::Member::Thin(_))
                    if cached_objects.contains_key(&loc) && lto.thin_selected_before(loc) =>
                {
                    (&[][..], None)
                }
                Some(coff_archive::Member::Thin(_)) => {
                    let (path, _) = archives[&loc.0].thin_member(&paths[loc.0], loc.1).context("thin member")?;
                    let bytes = lto.load_thin(&path).with_context(|| {
                        format!("cannot read thin archive member {} from {}", path.display(), paths[loc.0].display())
                    })?;
                    let bytes = rewrite_member.and_then(|rewrite| rewrite(bytes)).unwrap_or(bytes);
                    (bytes, Some(path))
                }
                Some(coff_archive::Member::Meta) | None => anyhow::bail!(
                    "{}: archive index names missing member at {:#x}",
                    bald_input_file_name::of_path(&paths[loc.0]),
                    loc.1
                ),
            };
            let length = if archives[&loc.0].lazy_object {
                0
            } else {
                u32::try_from(bald_input_file_name::of_path(&paths[loc.0]).len())?
            };
            let rank = u32::try_from(loc.0)?;
            let arrival = gnu.as_ref().map_or(0, |gnu| gnu.loaded(frontier.event()));
            let object = if let Some(object) = cached_objects.get_mut(&loc) {
                set_origin(object, length, rank, arrival);
                object.clone()
            } else {
                let name = match thin_path {
                    Some(_) => archives[&loc.0].thin_member(&paths[loc.0], loc.1).context("thin member")?.1,
                    None => archives[&loc.0].object_name(&paths[loc.0], loc.1),
                };
                let archive = &archives[&loc.0];
                let recorded = recorded.filter(|_| thin_path.is_none() && !archive.lazy_object);
                let link = (&*archives, paths);
                let mut object = match replay::member(recorded, link, (loc, name.clone()), bytes, names, symbol_cache)?
                {
                    Some(object) => Arc::new(object),
                    None if archive.lazy_object => lto.parse(name, bytes)?,
                    None => lto.parse_archive(name, bytes, &paths[loc.0], datas[loc.0], loc.1)?,
                };
                set_origin(&mut object, length, rank, arrival);
                cached_objects.insert(loc, object.clone());
                object
            };
            let symbols = cached_archive_symbols(&object, loc, names, symbol_cache, exports.gnu);
            if !exports.gnu && !symbols.weak_indices.is_empty() {
                // A newly loaded weak alias replaces a lazy name, preventing
                // later references from queuing its earlier archive provider.
                symbols.weak_ids.get_or_init(|| {
                    symbols.weak_indices.iter().map(|&i| names.intern(object.symbol_name(&object.symbols[i]))).collect()
                });
            }
            let selected = symbols.clone();
            if let Some(gnu) = &gnu {
                gnu.references_at(&symbols, loc.0, frontier.event());
            }
            let entry = parsed(&object, &symbols, names);
            let flagged = first && entry.requests_unloaded && taken.borrow().is_none();
            *fresh.borrow_mut() = Some(entry);
            object_locs.push(Some(loc));
            summaries.push(symbols);
            objects.push(object);
            if flagged {
                let inputs = (
                    (walk_base, &objects[..], &summaries[..], &object_locs[..]),
                    (import_base, &imports[..], &import_ids[..]),
                );
                let loaded = (&archive_claims, &loaded_archive_members, requesters.len());
                *taken.borrow_mut() = Some(bald_pe_extract_queue::Loaded::new(inputs, loaded));
            }
            Ok(selected)
        };
        let (_, mut live_state) = if let Some(gnu) = &gnu {
            bald_pe_extract_scan::walk::extend(state, gnu_reads.unwrap(), definer, load, |loc, id| {
                gnu.arrival(id, loc.0)
            })
        } else {
            let (symbol_count, eager_parsed, queue_defined, stage_two, lto_output) =
                queue_inputs.expect("lld-link mode prepares its queue");
            use bald_pe_extract_queue as queue;
            let defaults: rustc_hash::FxHashSet<usize> = requesters.iter().map(|&(slot, _)| slot).collect();
            let mut steps: Vec<(usize, queue::Step<'_>)> = (0..eager_count)
                .map(|i| {
                    (if lto_output[i] { slots[i] } else { definition_slots[i] }, queue::Step::Object(&eager_parsed[i]))
                })
                .chain(archives.keys().filter(|slot| !defaults.contains(slot)).map(|&s| (s, queue::Step::Library(s))))
                .collect();
            steps.sort_by_key(|&(slot, _)| slot);
            let walk = queue::Walk {
                symbol_count,
                defined: queue_defined,
                command_line: steps.into_iter().map(|(_, step)| step).collect(),
                deferred_libraries: &deferred_libraries,
                stage_two: &stage_two,
                // Each round replays the queue with every library known so far,
                // so the last round alone decides, with fallbacks in place.
                fallbacks: true,
                banned: &banned,
            };
            let mut load = load;
            let replay = &mut replay;
            let fresh = &fresh;
            let archives = &*archives;
            let lookups = (|slot| library_indexes.get(&slot), |slot, at: usize| archives[&slot].index[at].0);
            let load = |loc, reason: &usize, frontier: &archive_extract::Frontier<'_>| {
                if let Some(known) = replay.get(&loc) {
                    return Ok(known.clone());
                }
                let symbols = load(loc, reason, frontier)?;
                let loaded =
                    Arc::new(fresh.borrow_mut().take().unwrap_or(queue::Parsed { symbols, ..Default::default() }));
                replay.insert(loc, loaded.clone());
                if let Some(taken) = taken.borrow_mut().as_mut().filter(|taken| taken.replay.is_none()) {
                    taken.replay = Some(replay.clone());
                }
                Ok(loaded)
            };
            let (outcome, checkpoint) = queue::walk_with_optional(walk, &optional, lookups, load, lld_from)?;
            if first {
                *lld_resume = checkpoint
                    .zip(taken.take())
                    .map(|(checkpoint, loaded)| Box::new(queue::Resume { checkpoint, loaded }));
            }
            missing_definers.extend(outcome.missed);
            // Where lld-link would report a duplicate (LLD #31950), leave the
            // member out and run the pass again: links it accepts never do.
            let eager = (&objects[..eager_count], &summaries[..eager_count]);
            let suspects =
                bald_pe_selection_facts::replay::parse_suspects(outcome.suspects, force_multiple, cached_objects)?;
            for found in queue::duplicates(suspects.into_iter(), eager, |loc| cached_objects.get(&loc), names) {
                banned_more |= banned.insert(found);
            }
            // The objects loaded before the late roots lead the result; imports are not objects.
            let early = outcome.order[..outcome.stage_one].iter().filter(|loc| cached_objects.contains_key(loc));
            cache.stage_one = Some((eager_count + early.count(), Vec::new()));
            selection = Some(outcome.order);
            Ok((Default::default(), outcome.state))
        }?;
        if std::mem::take(&mut banned_more) {
            previous_state = None;
            continue;
        }
        // Both public and IAT spellings of a selected short import enter the
        // queue's definition set immediately, just like ordinary COFF symbols.
        // Decorated exports and directive aliases can require another pass.

        // A normal archive walk may have selected the first IR input. Run
        // its speculative roots before any LTO/code generation is allowed.
        if !runtime_checked
            && lto.has_ir()
            && let Some(roots) = bald_pe_extract_queue::runtime::roots(paths, archives, names, ar_index, lto, &objects)?
        {
            runtime_checked = true;
            runtime_roots = roots;
            if !runtime_roots.is_empty() {
                previous_state = Some(live_state);
                continue;
            }
        }
        // Exports are resolved only after the inputs and their references.
        for (object, symbols) in objects.iter().zip(&summaries).skip(export_scanned) {
            if symbols.exports {
                for target in object.export_directives(false).filter_map(bald_pe_symbol_plan::coff_local_export_target)
                {
                    export_roots.push((names.intern(target), Cow::Owned(target.to_vec())));
                }
            }
        }
        export_scanned = objects.len();
        if let Some(command) = command_exports.take() {
            if export_roots.is_empty() {
                export_roots = command;
            } else {
                export_roots.extend(command);
            }
        }
        // Each object's aliases are read once, across passes and rounds.
        aliases.sync(&objects, &summaries);
        aliases.scan_alternates(&objects, &summaries)?;
        if pending_optional.is_none() && aliases.alternates().is_empty() && (exports.gnu || export_roots.is_empty()) {
            end_state = Some(live_state);
            break;
        }

        // Normal extraction has stalled. Activate fallbacks only for names
        // that are genuinely referenced and still undefined. A COFF weak
        // external already carries its own auxiliary fallback and takes
        // precedence over a directive alias for the same public name.
        aliases.scan_weak(&objects, &summaries, names);
        let coff_weak = aliases.weak();
        let mut alternate_names = aliases.alternates();
        if !exports.gnu {
            alternate_names.sort_unstable_by(|a, b| a.0.cmp(b.0));
        }
        // LLD queues all native export roots before applying alternates,
        // in the same task-queue round (including decorated exports).
        let mut added = if !exports.gnu {
            export_roots::activate(
                &export_roots,
                exports,
                export_roots::Candidates {
                    names,
                    index: ar_index,
                    state: &mut live_state,
                    claims: &archive_claims,
                    weak: coff_weak,
                    aliases: &alternate_names,
                },
                missing_definers,
                &mut decorated_roots,
                pending_export_mangles,
            )?
        } else {
            false
        };
        for &(from, to) in &alternate_names {
            let from = names.intern(from);
            let to = names.intern(to);
            let requested =
                live_state.referenced_undefined(from) && !archive_claims.contains(&from) && !coff_weak.contains(&from);
            if requested {
                active_alias_targets.insert(to);
            }
            // lld-link mode's queue applies fallbacks itself, at lld-link's points.
            if requested
                && exports.gnu
                && !live_state.is_defined(to)
                && !archive_claims.contains(&to)
                && alternate_roots.insert(to)
            {
                if let Some(g) = &gnu {
                    g.reference_at(to, g.reference(from));
                }
                added = true;
            }
        }
        if !added {
            if let Some(pending) = pending_optional.take() {
                for (id, name) in pending {
                    if !live_state.is_defined(id) {
                        optional_gc_roots.insert(name.clone());
                    }
                    alternate_roots.insert(id);
                    optional.push(id);
                }
            } else {
                break;
            }
        }
        // The old full restart supplies these claims as eager definitions.
        // Apply them before deciding whether continuation is safe: COFF weak
        // aliases can legitimately omit their index spelling from definitions.
        live_state.add_definitions(archive_claims.iter().copied())?;
        previous_state = Some(live_state);
    }
    let walked = (passes == 1 && !lto.has_ir() && loads.is_some()).then(|| objects.clone()).zip(end_state);
    if let Some(gnu) = gnu {
        let arrival = |object: &ParsedCoff<'_>| gnu.key(object.origin.rank() as usize, object.origin.load_order());
        if objects.windows(2).any(|pair| arrival(&pair[0]) > arrival(&pair[1])) {
            objects.sort_by_key(arrival);
        }
        gnu.restore_events(gnu_member_events);
        if let (Some(loads), Some((walked, state))) = (loads, walked) {
            let (inputs, providers) = (datas.len(), gnu);
            let walk = bald_pe_extract_resume::Walk { inputs, entry, eager: eager_count, state, providers, loads };
            let cached = (&*missing_definers, names.import_names().len(), archives.len());
            *resume = bald_pe_extract_resume::Snapshot::new(walk, (walked, &summaries), cached).map(Box::new);
        }
    }
    if let Some(selection) = selection {
        // The command line's objects, then the last pass's members in load order.
        let mut at: rustc_hash::FxHashMap<(usize, u64), usize> = Default::default();
        for (index, loc) in object_locs.iter().enumerate() {
            if let Some(loc) = loc {
                at.insert(*loc, index);
            }
        }
        let mut taken: Vec<Option<ParsedCoff<'a>>> = objects.into_iter().map(Some).collect();
        let mut kept: Vec<_> = (0..taken.len()).filter(|&i| object_locs[i].is_none()).collect();
        kept.extend(selection.iter().filter_map(|loc| at.get(loc).copied()));
        objects = kept.into_iter().filter_map(|i| taken[i].take()).collect();
        let selected: rustc_hash::FxHashSet<_> = selection.into_iter().collect();
        let eager = eager_imports.len();
        let mut index = 0;
        imports.retain(|import| {
            index += 1;
            index <= eager || selected.contains(&import.member)
        });
    }
    phase("pe-archive-extract");
    Ok((objects, imports))
}

/// A member's name and bytes for a speculative parse, named as its load
/// names it; for a thin member (read only when `thin`), also its path and
/// unrewritten bytes, which its load then takes rather than read it again,
/// and the dependency notes that load makes.
type Speculated<'a> = (String, &'a [u8], Option<(std::path::PathBuf, &'a [u8], Vec<std::path::PathBuf>)>);

fn speculative_member<'a>(
    archives: &rustc_hash::FxHashMap<usize, bald_pe_extract_types::CachedArchive<'a>>,
    paths: &[std::path::PathBuf],
    key: (usize, u64),
    thin: bool,
    context: &bald_input_load::InputContext<'a>,
    rewrite: Option<&bald_pe_extract_types::MemberRewrite<'a>>,
) -> Option<Speculated<'a>> {
    let archive = archives.get(&key.0)?;
    match archive.member(key.1)? {
        coff_archive::Member::Coff(bytes) => Some((archive.object_name(&paths[key.0], key.1), bytes, None)),
        coff_archive::Member::Thin(_) if thin => {
            let (path, name) = archive.thin_member(&paths[key.0], key.1)?;
            let (raw, deferred) = context.dependency_ledger().deferring(|| bald_input_load::mmap_input(context, &path));
            let raw = raw.ok()?;
            Some((name, rewrite.and_then(|rewrite| rewrite(raw)).unwrap_or(raw), Some((path, raw, deferred))))
        }
        coff_archive::Member::Thin(_) | coff_archive::Member::Import(_) | coff_archive::Member::Meta => None,
    }
}

fn set_origin(object: &mut ParsedCoff<'_>, length: u32, rank: u32, arrival: u32) {
    if object.origin.archive_name_len() != length
        || object.origin.rank() != rank
        || arrival != 0 && object.origin.load_order() != arrival
    {
        let mut origin = object.origin.with_archive_name_len(length).with_rank(rank);
        if arrival != 0 {
            origin = origin.with_load_order(arrival, true);
        }
        Arc::make_mut(object).origin = origin;
    }
}
