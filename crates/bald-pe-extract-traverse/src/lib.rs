use anyhow::Result;
use archive_extract::SymbolIds as _;
use bald_archive_extract as archive_extract;
use bald_coff_archive as coff_archive;
use bald_pe_extract_types::{MemberKey, direct_object_key};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::borrow::Cow;
use std::sync::Arc;

use bald_pe_driver_lto::lto;
use bald_pe_extract_export_roots as export_roots;
use bald_pe_extract_scan::command_line;
use bald_pe_extract_scan::providers as gnu;
use bald_pe_extract_types::{
    ArchiveSymbols, ExportRoots, ExtractionCache, ParsedCoff, cached_archive_symbols, cached_archive_symbols_all,
};
enum PreparedWalk<'a> {
    Gnu(&'a gnu::Providers, bald_pe_extract_scan::events::Reads),
    Lld {
        symbol_count: usize,
        eager_parsed: &'a [bald_pe_extract_steps::Parsed],
        queue_defined: Vec<usize>,
        stage_two: Vec<usize>,
        lto_output: Vec<bool>,
    },
}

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
    pub resume: &'ctx mut Checkpoint<'a>,
    /// The lowercase path a directive's library name resolves to.
    pub speller: Option<&'ctx Spell<'ctx>>,
}
/// How a link resolves a directive's library name, to a lowercase path.
pub type Spell<'s> = dyn Fn(&[u8]) -> Vec<u8> + Send + Sync + 's;
#[derive(Default)]
pub enum Checkpoint<'a> {
    #[default]
    Empty,
    Gnu(Box<bald_pe_extract_resume::Snapshot<'a>>),
    Lld(LldResume<'a>),
}
type LldResume<'a> = Box<bald_pe_extract_walk::Resume<'a>>;
pub fn extract<'a>(
    par: &bald_par::Par,
    input: Input<'_, '_, 'a>,
) -> Result<(Vec<ParsedCoff<'a>>, Vec<coff_archive::ShortImport>)> {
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
        resume,
        speller,
    } = input;
    let ExtractionCache {
        names,
        scan_groups,
        gnu_member_events,
        gnu_export_slots,
        eager_imports,
        imports_chosen,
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
        provider_entries,
        import_aliases,
        replay: recorded_members,
        arm64ec,
        types_ahead,
        archive_origins,
        ..
    } = cache;
    check_inputs(paths.len(), datas.len(), objects.len(), object_slots.len())?;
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
    // A library loaded whole defines what it imports only when it is read: a
    // library before it can have provided the name by then.
    let whole = if *imports_chosen { 0 } else { eager_imports.len() };
    let whole_names: Vec<(usize, usize)> = (eager_imports[..whole].iter().zip(&import_ids))
        .flat_map(|(import, &(public, slot))| [public, slot].map(|id| (import.member.0, id)))
        .collect();
    // Cache compact symbol IDs once per object. Repeated reachability rounds
    // must not clone and rehash every long C++ name in the corpus.
    let keyed: Vec<_> = objects
        .iter()
        .zip(object_slots.iter())
        .map(|(object, &slot)| (object.as_ref(), direct_object_key(slot)))
        .collect();
    let mut summaries = cached_archive_symbols_all(par, &keyed, names, symbol_cache, exports.gnu);
    let eager_count = summaries.len();
    let slots: Cow<'_, [usize]> = if retained_native_members.is_empty() {
        Cow::Borrowed(object_slots)
    } else {
        let mut slots = object_slots.clone();
        for (member, object) in retained_native_members.iter() {
            let loc = member.location();
            cached_objects.insert(member.object_key(), object.clone());
            summaries.push(cached_archive_symbols(object, member.object_key(), names, symbol_cache, exports.gnu));
            slots.push(loc.0);
            objects.push(object.clone());
        }
        Cow::Owned(slots)
    };
    // Generated definitions and alias references (LTO output, `<...>`
    // inputs such as GNU `<auto-import>`) stand for the command line that
    // caused them, so they reach members as a command-line reference would.
    let definition_slots = bald_pe_extract_types::DefinitionSlots::derive(&slots, datas.len(), |slot| {
        lto.is_generated(datas[slot]) || paths[slot].as_os_str().as_encoded_bytes().starts_with(b"<")
    })
    .map_err(|slot| anyhow::anyhow!("PE object slot {slot} exceeds the input list"))?;
    // GNU ld treats a weak external as no definition and pulls a member that
    // defines the name; only lld-link lets the alias keep the member out.
    let weak_defined = if !exports.gnu {
        let inputs = bald_pe_extract_weak::WeakInputs::new(&objects, &summaries, &definition_slots, &slots)
            .ok_or_else(|| anyhow::anyhow!("inconsistent PE weak extraction inputs"))?;
        inputs.definitions(par, ar_index, names)
    } else {
        Vec::new()
    };
    phase("pe-archive-names");
    // A command-line local export is the same liveness root as an embedded
    // `.drectve` export. Forwarders name another DLL and therefore pull no
    // local member.
    *pending_export_mangles = false;
    let mut command_exports: Option<Vec<export_roots::Root<'_>>> = Some(
        exports
            .requests
            .iter()
            .filter_map(bald_pe_extract_types::explicit_local_export_target)
            .map(|name| (names.intern(name), Cow::Borrowed(name), None))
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
    let mut late_exports = Default::default();
    // A corrupt archive index can claim a name a member does not define:
    // remember location and claim across rounds, or it is appended again.
    let mut loaded_archive_members: rustc_hash::FxHashSet<(usize, u64)> = imports
        .iter()
        .map(|import| import.member)
        .chain(retained_native_members.iter().map(|(member, _)| member.location()))
        .collect();
    let mut archive_claims: rustc_hash::FxHashSet<usize> = Default::default();
    let mut previous_state: Option<archive_extract::IdState> = None;
    // Fetches lld-link mode leaves out where lld-link would report a duplicate.
    let mut banned: rustc_hash::FxHashSet<((usize, u64), usize)> = Default::default();
    let mut banned_more = false;
    // lld-link mode replays its task queue each pass: each loaded member's
    // symbols and the libraries it queues, by location.
    let mut queued: rustc_hash::FxHashMap<&str, Vec<usize>> = Default::default();
    requesters.iter().for_each(|(slot, by)| queued.entry(by).or_default().push(*slot));
    let queued_by = |name: &str| -> Vec<usize> { queued.get(name).cloned().unwrap_or_default() };
    let deferred_libraries: Vec<usize> = (requesters.iter())
        .filter(|(_, by)| by == "<command line>" || by == "/INFERASANLIBS")
        .map(|&(slot, _)| slot)
        .collect();
    let spelling = |slot: usize| paths[slot].as_os_str().as_encoded_bytes().to_ascii_lowercase();
    let deferred: Vec<(usize, Vec<u8>)> = (deferred_libraries.iter()).map(|&slot| (slot, spelling(slot))).collect();
    let read = bald_pe_extract_requests::ReadLibraries::new(archives.keys().map(|&slot| paths[slot].as_path()));
    // What an object's directives ask of libraries: those it queues, those it
    // suppresses, and whether it names one not read yet.
    let directives = |object: &ParsedCoff<'a>| {
        let own = queued_by(&object.name);
        let (libraries, suppresses) = match speller.filter(|_| object.name != "<command line>") {
            Some(spell) => {
                let own: Vec<(usize, Vec<u8>)> = own.into_iter().map(|slot| (slot, spelling(slot))).collect();
                bald_pe_extract_requests::deferred_directives(object, &own, &deferred, |name| spell(name))
            }
            None => (own, Vec::new()),
        };
        (libraries, suppresses, !exports.gnu && read.named_by(object))
    };
    let entry_of = |object: &ParsedCoff<'a>,
                    symbols: &Arc<ArchiveSymbols>,
                    intern: &mut dyn FnMut(&[u8]) -> usize,
                    (libraries, suppresses, requests_unloaded): (Vec<usize>, Vec<usize>, bool)| {
        bald_pe_extract_steps::Parsed {
            symbols: symbols.clone(),
            libraries,
            alternates: bald_pe_extract_steps::alternates(object, symbols, &mut *intern),
            anti_dependencies: symbols
                .weak_indices
                .iter()
                .filter_map(|&index| {
                    let symbol = bald_coff_types::SymbolId::from_usize_unchecked(index);
                    (object.weak_search(symbol) == Some(bald_coff_types::IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY))
                        .then(|| intern(object.symbol_name_at(symbol)))
                })
                .collect(),
            requests_unloaded,
            suppresses,
        }
    };
    let parsed = |object: &ParsedCoff<'a>, symbols: &Arc<ArchiveSymbols>, intern: &mut dyn FnMut(&[u8]) -> usize| {
        entry_of(object, symbols, intern, directives(object))
    };
    let mut replay = Default::default();
    let retained: Vec<_> = (retained_native_members.iter().zip(&summaries[eager_count..]))
        .map(|((member, object), symbols)| (member.location(), parsed(object, symbols, &mut |name| names.intern(name))))
        .collect();
    // Each object's member location, and the last pass's selection: a pass
    // replays the queue, so its members, not every pass's, are the result.
    let mut object_locs: Vec<Option<MemberKey>> = vec![None; objects.len()];
    for (index, (loc, _)) in retained_native_members.iter().enumerate() {
        object_locs[eager_count + index] = Some(*loc);
    }
    let mut selection = None;
    let keep_out: rustc_hash::FxHashSet<usize> =
        (weak_defined.iter().copied()).chain(import_ids.iter().flat_map(|&(public, slot)| [public, slot])).collect();
    let mut gnu = exports
        .gnu
        .then(|| {
            let candidates = gnu::Providers::cached_candidates(provider_candidates, archives.len(), provider_entries);
            gnu::Providers::new(
                paths,
                scan_groups,
                candidates,
                names,
                &summaries[..eager_count],
                definition_slots.as_slice(),
            )
        })
        .transpose()?;
    if let Some(gnu) = &mut gnu {
        if exports.auto_import {
            let aliases = gnu::Providers::cached_aliases(par, import_aliases, names, archives);
            gnu.auto_imports(aliases, ar_index);
        }
        gnu.restore_events(gnu_member_events);
        for (index, (loc, object)) in retained_native_members.iter().enumerate() {
            let slot = loc.location().0;
            let arrival = gnu.load_event(slot, gnu::LoadOrder::from_raw(object.origin.load_order()))?;
            gnu.references_at(&summaries[eager_count + index], slot, arrival);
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
    // Only GNU's walk replays these. The command-line roots read only the
    // names the eager objects reference.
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
    let command_line_roots = initial_definers.as_deref().map_or_else(Vec::new, |definers| {
        command_line::roots(
            command_line::Inputs {
                summaries: &summaries[..eager_count],
                slots: object_slots,
                definition_slots: &definition_slots,
                definers,
                ranks: definer_ranks,
                symbol_count: names.symbol_count(),
            },
            |id| keep_out.contains(&id),
        )
    });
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
    // A pass that adds export roots continues where the late roots start.
    let mut stage = None;
    // The command line's queue entries, with the delay-load helper they were
    // made for and whether that is a late root: the same in every pass.
    let mut eager_entries: Option<(Option<usize>, Vec<bald_pe_extract_steps::Parsed>, Option<usize>)> = None;
    let may_add_roots = !exports.gnu
        && (command_exports.as_ref().is_some_and(|roots| !roots.is_empty())
            || summaries.iter().any(|symbols| symbols.exports));
    loop {
        passes += 1;
        if !runtime_checked
            && lto.has_ir()
            && let Some(roots) = bald_pe_extract_runtime::roots(par, paths, archives, names, ar_index, lto, &objects)?
        {
            runtime_checked = true;
            runtime_roots = roots;
        }
        let mut eager = bald_archive_providers::Symbols::default();
        // A GNU data import records its IAT spelling in both slots; code
        // imports also supply the public thunk.
        for &(public, indirect) in &import_ids[whole..] {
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
        eager.undefined.extend(runtime_roots.iter().copied());

        // Continue the completed graph instead of rebuilding every loaded member's
        // definitions and references. A malformed index can lie about
        // definitions, so it keeps the full restart.
        let previous = previous_state.take().filter(|state| state.can_extend());
        let initial = if previous.is_some() || !exports.gnu { Vec::new() } else { summaries.clone() };
        // GNU's walk replays the command line's queue, then the members
        // selected so far; continuation has nothing new to replay.
        let command_line = if initial.len() >= eager_count { &command_line_roots[..] } else { &[][..] };
        let state = match previous {
            Some(state) => state,
            None => archive_extract::IdState::new(names.symbol_count())?,
        };
        let walk = if let Some(g) = &gnu {
            let timed: Vec<_> = gnu_exports
                .iter()
                .copied()
                .chain(alternate_roots.ordered.iter().map(|&id| (g.reference(id), id, false)))
                .collect();
            let reads = bald_pe_extract_scan::events::Reads::new(
                g,
                &initial,
                (&slots, &objects, &definition_slots, eager_count),
                &eager,
                &whole_names,
                command_line,
                &timed,
            )?;
            PreparedWalk::Gnu(g, reads)
        } else {
            if *arm64ec {
                bald_pe_library_index::index_ec_libraries(par, archives, library_indexes, names);
            } else {
                let known = &*names;
                bald_pe_library_index::index_libraries(par, archives, library_indexes, exports.i386, |name| {
                    known.lookup(name)
                });
            }
            // lld-link roots the delay-load helper with the entry point, after
            // reading the inputs, not with the command line's /INCLUDEs.
            let helper = names.lookup(if exports.i386 { b"___delayLoadHelper2@8" } else { b"__delayLoadHelper2" });
            if eager_entries.as_ref().is_some_and(|(made_for, ..)| *made_for != helper) {
                eager_entries = None;
            }
            let (_, eager_parsed, helper_root) = &*eager_entries.get_or_insert_with(|| {
                let mut helper_root = None;
                let eager = (&objects[..eager_count], &summaries[..eager_count]);
                bald_pe_extract_member::ahead::intern_asked(par, eager.0, eager.1, names);
                let known = &*names;
                let mut entries: Vec<_> = (par.iter(eager.0).zip(eager.1))
                    .map(|(object, symbols)| {
                        parsed(object, symbols, &mut |name| known.lookup(name).expect("interned above"))
                    })
                    .collect();
                for ((object, symbols), parsed) in eager.0.iter().zip(eager.1).zip(&mut entries) {
                    if object.name == "<command line>" {
                        parsed.libraries.retain(|slot| !deferred_libraries.contains(slot));
                    }
                    if object.name == "<command line>" && helper.is_some_and(|h| symbols.undefined.contains(&h)) {
                        let mut symbols = (**symbols).clone();
                        symbols.undefined.retain(|&id| Some(id) != helper);
                        (parsed.symbols, helper_root) = (Arc::new(symbols), helper);
                    }
                }
                (helper, entries, helper_root)
            });
            // LTO output defines what bitcode defined before its members were
            // chosen: one output's reference to a name another defines (a
            // regular LTO module's, to an inline function a ThinLTO module
            // keeps) fetches nothing. Weak names apply only where they are read.
            let lto_output: Vec<bool> = (0..eager_count).map(|i| lto.is_generated(datas[slots[i]])).collect();
            let weak: rustc_hash::FxHashSet<usize> = (0..eager_count)
                .filter(|&i| lto_output[i])
                .flat_map(|i| summaries[i].weak_ids.get().into_iter().flatten().copied())
                .chain(weak_defined.iter().copied())
                .collect();
            // An import an earlier pass loaded is loaded again: were its
            // names defined ahead, an ARM64EC one's `f` would keep its
            // library from offering `#f`.
            let loaded: rustc_hash::FxHashSet<usize> =
                (import_ids[eager_imports.len()..].iter()).flat_map(|&(public, slot)| [public, slot]).collect();
            let ahead = |id: &usize| !archive_claims.contains(id) && !weak.contains(id) && !loaded.contains(id);
            let defined: Vec<usize> = (eager.defined.iter().copied())
                .filter(ahead)
                .chain((0..eager_count).filter(|&i| lto_output[i]).flat_map(|i| summaries[i].defined.iter().copied()))
                .chain(retained.iter().flat_map(|(_, parsed)| {
                    let symbols = &parsed.symbols;
                    symbols.defined.iter().chain(symbols.additional_defined()).copied()
                }))
                .collect();
            // Fallbacks and optional names are no roots: the queue references
            // them itself, at lld-link's points.
            let stage_two = eager.undefined.iter().copied().chain(*helper_root).collect();
            PreparedWalk::Lld {
                symbol_count: names.symbol_count(),
                eager_parsed,
                queue_defined: defined,
                stage_two,
                lto_output,
            }
        };
        // The last round's checkpoint, where its loads are still this round's.
        let (walk_base, import_base) = (objects.len(), imports.len());
        let first =
            passes == 1 && !exports.gnu && !lto.has_ir() && rewrite_member.is_none() && !bald_env::pe_resume_disabled();
        let mut held = bald_pe_extract_walk::WalkMut {
            objects: &mut objects,
            summaries: &mut summaries,
            locs: &mut object_locs,
            imports: &mut imports,
            import_ids: &mut import_ids,
            claims: &mut archive_claims,
            members: &mut loaded_archive_members,
            replay: &mut replay,
        };
        // A test build walks a resumed round afresh too, from the state before it.
        let mut before = (bald_env::test_hooks() && !exports.gnu).then(|| held.state());
        let lld_from = (if first && matches!(resume, Checkpoint::Lld(_)) {
            match std::mem::take(resume) {
                Checkpoint::Lld(saved) => Some(saved),
                Checkpoint::Gnu(_) | Checkpoint::Empty => None,
            }
        } else {
            None
        })
        .and_then(|resume| {
            let kept = |loc: MemberKey| cached_objects.contains_key(&loc.object_key());
            let (checkpoint, entry, kept_stage) = resume.resume(&mut held, requesters, kept, |object, symbols| {
                parsed(object, symbols, &mut |name| names.intern(name))
            })?;
            stage = kept_stage;
            Some((checkpoint, entry))
        });
        let recorded =
            recorded_members.as_deref().filter(|_| !exports.gnu && !lto.has_ir() && rewrite_member.is_none());
        let inputs = bald_pe_extract_member::Inputs {
            archives,
            paths,
            datas,
            context,
            thin_ahead,
            rewrite: *rewrite_member,
            recorded,
            definers: ar_index,
            gnu: gnu.as_ref(),
            gnu_mode: exports.gnu,
            arm64ec: *arm64ec,
            types_ahead: types_ahead.as_deref(),
        };
        let mut caches = bald_pe_extract_member::Caches {
            objects: cached_objects,
            symbols: symbol_cache,
            names,
            lto,
            speculated: &mut speculated,
            loads: loads.as_mut(),
            ahead: Default::default(),
        };
        caches.ahead.wait_for(par, &held.objects[..eager_count]);
        let (_, mut live_state) = match walk {
            PreparedWalk::Gnu(gnu, reads) => {
                let definer = |id| {
                    let member = gnu.resolve(id, ar_index);
                    if member.is_none() {
                        missing_definers.insert(id);
                    }
                    member
                };
                let load = |loc, reason: &usize, frontier: &archive_extract::Frontier<'_>| {
                    let load =
                        bald_pe_extract_member::load(par, &mut held, (&inputs, &mut caches), loc, *reason, frontier)?;
                    Ok(load.symbols().clone())
                };
                bald_pe_extract_scan::walk::extend_with_retry(
                    state,
                    reads,
                    definer,
                    load,
                    |loc, id| gnu.arrival(id, loc.0),
                    |name, member| {
                        gnu.direct_after_import(name, member, ar_index)
                            .or_else(|| gnu.after_weak(name, member, ar_index, archives))
                    },
                )
            }
            PreparedWalk::Lld { symbol_count, eager_parsed, queue_defined, stage_two, lto_output } => {
                use bald_pe_extract_member::loader as member;
                use bald_pe_extract_queue as queue;
                let defaults: rustc_hash::FxHashSet<usize> = requesters.iter().map(|&(slot, _)| slot).collect();
                let whole_imports = bald_pe_extract_steps::whole_imports(&whole_names);
                // A library `/wholearchive` loaded whole has nothing left to offer.
                let offers = |slot: &usize| !defaults.contains(slot) && !archive_origins.contains_key(&paths[*slot]);
                let mut steps: Vec<(usize, bald_pe_extract_steps::Step<'_>)> = (0..eager_count)
                    .map(|i| {
                        (
                            if lto_output[i] { slots[i] } else { definition_slots.as_slice()[i] },
                            bald_pe_extract_steps::Step::Object(&eager_parsed[i]),
                        )
                    })
                    .chain(
                        whole_imports
                            .iter()
                            .map(|(slot, parsed)| (*slot, bald_pe_extract_steps::Step::Imports(parsed))),
                    )
                    .chain(
                        archives
                            .keys()
                            .filter(|slot| offers(slot))
                            .map(|&s| (s, bald_pe_extract_steps::Step::Library(s))),
                    )
                    .collect();
                steps.sort_by_key(|&(slot, _)| slot);
                // lld-link keeps what it loaded before code generation.
                let loaded =
                    retained.iter().map(|(member, parsed)| bald_pe_extract_steps::Step::Loaded(*member, parsed));
                let walk = queue::Walk {
                    symbol_count,
                    defined: queue_defined,
                    command_line: steps.into_iter().map(|(_, step)| step).chain(loaded).collect(),
                    deferred_libraries: &deferred_libraries,
                    stage_two: &stage_two,
                    // Each round replays the queue with every library known so far,
                    // so the last round alone decides, with fallbacks in place.
                    fallbacks: true,
                    banned: &banned,
                    late_exports: &late_exports,
                };
                let archives = &*archives;
                let lookups = (|slot| library_indexes.get(&slot), |slot, at: usize| archives[&slot].index[at].0);
                let requesters = requesters.len();
                let mut keep = member::Keep { base: (walk_base, import_base), requesters, taken: None };
                let shadow = (bald_env::test_hooks() && (lld_from.is_some() || stage.is_some())).then(|| walk.clone());
                let behind = bald_pe_extract_member::behind::Behind::new(caches.names.table());
                let (outcome, checkpoint) = par.in_place_scope(|par, scope| {
                    let load = member::Loader {
                        par,
                        walk: &mut held,
                        inputs: &inputs,
                        caches: &mut caches,
                        entry: &parsed,
                        keep: first.then_some(&mut keep),
                        behind: (scope, &behind),
                    };
                    let stage = may_add_roots.then_some(&mut stage);
                    let walked = queue::walk_with_optional(par, walk, &optional, lookups, load, lld_from, stage);
                    behind.resume(scope);
                    walked
                })?;
                caches.ahead.finish(&mut caches.lto.thin);
                if let (Some(walk), Some(before)) = (shadow, before.as_mut()) {
                    // The same selection and state as walking afresh, or the checkpoint missed state.
                    let mut fresh = before.walk();
                    caches.ahead = Default::default();
                    // One member at a time, too.
                    let load = |loc, reason: &usize, frontier: &archive_extract::Frontier<'_>| {
                        let step = (loc, *reason, frontier);
                        bald_pe_extract_member::queue_load(par, &mut fresh, (&inputs, &mut caches), &parsed, step)
                    };
                    let (walked, _) = queue::walk_with_optional(par, walk, &optional, lookups, load, None, None)?;
                    let mut differs = held.differs(&fresh);
                    differs.extend(queue::outcome_differs(&outcome, &walked));
                    anyhow::ensure!(differs.is_empty(), "a resumed selection walk differs: {}", differs.join(", "));
                }
                if first {
                    *resume = checkpoint
                        .zip(keep.taken)
                        .map(|(checkpoint, loaded)| {
                            Box::new(bald_pe_extract_walk::Resume { checkpoint, loaded, stage: None })
                        })
                        .map_or(Checkpoint::Empty, Checkpoint::Lld);
                }
                missing_definers.extend(outcome.missed);
                for id in outcome.optional {
                    if let Some(name) = names.name(id) {
                        optional_gc_roots.insert(name.to_vec());
                    }
                }
                // Where lld-link would report a duplicate (LLD #31950), leave the
                // member out and run the pass again: links it accepts never do.
                let eager = (&objects[..eager_count], &summaries[..eager_count]);
                let suspects =
                    bald_pe_selection_facts::replay::parse_suspects(outcome.suspects, force_multiple, cached_objects)?;
                for found in bald_pe_extract_requests::duplicates(
                    par,
                    suspects.into_iter(),
                    eager,
                    |loc| cached_objects.get(&MemberKey::new(loc)?.object_key()),
                    names,
                    |object, tell| lto.bitcode_definitions(object.data, tell),
                ) {
                    banned_more |= banned.insert(found);
                }
                selection = Some((outcome.order, outcome.stage_one));
                Ok((Default::default(), outcome.state))
            }
        }?;
        if std::mem::take(&mut banned_more) {
            previous_state = None;
            continue;
        }
        // Decorated exports and directive aliases can require another pass.

        // A normal archive walk may have selected the first IR input. Run
        // its speculative roots before any LTO/code generation is allowed.
        if !runtime_checked
            && lto.has_ir()
            && let Some(roots) = bald_pe_extract_runtime::roots(par, paths, archives, names, ar_index, lto, &objects)?
        {
            runtime_checked = true;
            runtime_roots = roots;
            if !runtime_roots.is_empty() {
                previous_state = Some(live_state);
                continue;
            }
        }
        // Exports are resolved only after the inputs and their references.
        for ((object, symbols), loc) in objects.iter().zip(&summaries).zip(&object_locs).skip(export_scanned) {
            if symbols.exports {
                for target in
                    object.export_directives_in::<false>().filter_map(bald_pe_symbol_plan::coff_local_export_target)
                {
                    export_roots.push((
                        names.intern(target),
                        Cow::Owned(target.to_vec()),
                        loc.map(|loc| loc.location()),
                    ));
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
        aliases.sync(par, &objects, &summaries);
        aliases.scan_alternates(par, &objects, &summaries)?;
        if pending_optional.is_none() && aliases.alternates().is_empty() && (exports.gnu || export_roots.is_empty()) {
            end_state = Some(live_state);
            break;
        }

        // Normal extraction has stalled. Activate fallbacks only for names
        // that are genuinely referenced and still undefined. A COFF weak
        // external already carries its own auxiliary fallback and takes
        // precedence over a directive alias for the same public name.
        aliases.scan_weak(par, &objects, &summaries, names);
        let coff_weak = aliases.weak();
        let mut alternate_names = aliases.alternates();
        if !exports.gnu {
            alternate_names.sort_unstable_by(|a, b| a.0.cmp(b.0));
        }
        let entry_member = names.lookup(entry.as_bytes()).and_then(|id| ar_index.get(id).copied().flatten());
        // LLD queues all native export roots before applying alternates,
        // in the same task-queue round (including decorated exports).
        let mut added = if let Some((order, stage_one)) = &selection {
            export_roots::activate(
                &export_roots,
                exports,
                export_roots::Candidates {
                    names,
                    index: ar_index,
                    state: &mut live_state,
                    claims: &archive_claims,
                    weak: coff_weak,
                    eager: &summaries[..eager_count],
                    aliases: &alternate_names,
                    early: &order[..*stage_one].iter().copied().collect(),
                    entry: entry_member,
                },
                missing_definers,
                (&mut decorated_roots, &mut late_exports),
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
    if let Checkpoint::Lld(saved) = resume {
        saved.stage = stage;
    }
    let walked = (passes == 1 && !lto.has_ir() && loads.is_some()).then(|| objects.clone()).zip(end_state);
    if let Some(mut gnu) = gnu {
        gnu.loads().order(&mut objects)?;
        gnu.restore_events(gnu_member_events);
        if let (Some(loads), Some((walked, state))) = (loads, walked) {
            let (inputs, providers) = (datas.len(), gnu);
            let walk = bald_pe_extract_resume::Walk { inputs, entry, eager: eager_count, state, providers, loads };
            let cached = (&*missing_definers, names.import_names().len(), archives.len());
            *resume = bald_pe_extract_resume::Snapshot::new(walk, (walked, &summaries), cached)
                .map_or(Checkpoint::Empty, |s| Checkpoint::Gnu(Box::new(s)));
        }
    }
    if let Some((selection, stage_one)) = selection {
        let (kept, early) = bald_pe_extract_member::selected_objects(&object_locs, &selection, stage_one);
        cache.stage_one = Some((early, Vec::new()));
        if let Some(kept) = kept {
            let mut taken: Vec<Option<ParsedCoff<'a>>> = objects.into_iter().map(Some).collect();
            objects = kept.into_iter().filter_map(|i| taken[i].take()).collect();
        }
        let eager = eager_imports.len();
        // Few of the members are imports, so look the others up among those.
        let mut selected: rustc_hash::FxHashSet<_> = imports[eager..].iter().map(|import| import.member).collect();
        let kept: rustc_hash::FxHashSet<_> = if selected.is_empty() {
            Default::default()
        } else {
            selection.into_iter().filter(|member| selected.remove(member)).collect()
        };
        let mut index = 0;
        imports.retain(|import| {
            index += 1;
            index <= eager || kept.contains(&import.member)
        });
    }
    phase("pe-archive-extract");
    Ok((objects, imports))
}

fn check_inputs(paths: usize, datas: usize, objects: usize, slots: usize) -> Result<()> {
    anyhow::ensure!(paths == datas, "PE extraction needs one path per input");
    anyhow::ensure!(objects == slots, "PE extraction needs one input slot per eager object");
    Ok(())
}

#[test]
fn weak_passes_require_paired_eager_inputs() {
    assert!(check_inputs(3, 3, 2, 2).is_ok());
    for (paths, datas, objects, slots) in [(3, 2, 2, 2), (2, 3, 2, 2), (3, 3, 1, 2), (3, 3, 2, 1)] {
        assert!(check_inputs(paths, datas, objects, slots).is_err());
    }
}
