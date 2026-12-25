use bald_fast_relink_plan::ForeignChanges;
use bald_input_cache_state::CacheCommit;
use bald_input_load::InputContext;
use bald_macho_incr_changed::{Changed, Changes, changed_objects, link_candidates};
use bald_macho_incr_image::{image::OutputImage, overlay::Overlay};
use bald_macho_incr_linkedit::linkedit::SymbolOptions;
use bald_macho_incr_place::place::Split;
use bald_macho_incr_slots::{LocalSlot, LocalSource, NewSlots};
use bald_macho_incr_state::StateView;
use bald_macho_patch_snapshot::Snapshot;
use bald_output_io::OutputTransaction;
use std::path::Path;

pub struct PatchRequest<'a, 'link, 'cache> {
    pub context: &'a InputContext<'link>,
    pub cache: CacheCommit<'cache>,
    pub output: &'a Path,
    pub transaction: &'a OutputTransaction,
    pub split: Split,
    pub symbols: SymbolOptions<'a>,
    pub dylibs: bald_macho_incr_imports::DylibSearch<'a>,
    pub no_weak_imports: bool,
    pub optimize_hints: bool,
    pub no_inits: bool,
    pub hidden_archives: &'a [std::path::PathBuf],
    /// Names command-line roots require to remain defined. Their values may
    /// change when no retained address consumer prevents it.
    pub required: &'a [&'a str],
    pub entry: Option<&'a str>,
    pub static_executable: bool,
    pub init: Option<&'a str>,
    /// Whether `--stats` asked for the objects and symbols a patch places.
    pub stats: bool,
    /// Whether the full link moves constant `__DATA` sections to
    /// `__DATA_CONST` for an image of this architecture, renaming nothing else.
    pub data_const: &'a dyn Fn(bald_macho_core::Arch) -> bool,
}

/// `phase` names each finished stage, for `--stats`.
pub fn patch(
    par: &bald_par::Par,
    request: &PatchRequest<'_, '_, '_>,
    changes: &ForeignChanges,
    phase: &mut dyn FnMut(&str),
) -> Result<(), bald_relink_reason::Decline> {
    let cache_path = request.cache.cache_path().ok_or("no relink cache")?;
    let state_path = bald_macho_incr_state::path_beside(cache_path);
    let snapshot_path = bald_macho_patch_snapshot::path_beside(cache_path);
    // The driver tries no such patch of a link that writes a map.
    #[cfg(unix)]
    let plain = bald_macho_patch::patch::PatchRequest {
        context: request.context,
        cache: request.cache,
        output: request.output,
        transaction: request.transaction,
        map: false,
    };
    let state_file = match bald_input_cache_io::open_regular::<false>(&state_path) {
        Ok(file) => file,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            // Some derived layouts retain only the ordinary snapshot. It
            // proves unchanged shapes and relocation windows before copying
            // body bytes; structural edits still decline and fully relink.
            #[cfg(not(unix))]
            return Err("no incremental state".into());
            #[cfg(unix)]
            return bald_macho_patch::patch::patch(par, &plain, changes).map_err(bald_relink_reason::Decline::proof);
        }
        Err(_) => return Err("no incremental state".into()),
    };
    if !bald_output_clone::hold(&state_file) {
        return Err("the incremental state is being written".into());
    }
    // SAFETY: a read-only view of a state file that is replaced by renaming a new one over it, which leaves this
    // mapping intact, or written in place only once no one holds it, as `state_file` does while open.
    let state_map = unsafe { memmap2::Mmap::map(&state_file) }.map_err(|_| "no incremental state")?;
    // A plain-byte patch reads only object names here, and renames them in
    // a checked copy after the link; the general placer checks it first.
    #[cfg(unix)]
    {
        use bald_macho_incr_state::ObjectNames;
        // Read, not advised: `madvise` faulted them in one at a time (9.5 against 5-6 ms, evicted).
        let read = |range: Option<(usize, usize)>| {
            if let Some((at, len)) =
                range.filter(|&(at, len)| at.checked_add(len).is_some_and(|end| end <= state_map.len()))
            {
                let mut buffer = vec![0u8; len];
                let _ = std::os::unix::fs::FileExt::read_exact_at(&state_file, &mut buffer, at as u64);
            }
        };
        read(ObjectNames::records(&state_map));
        read(ObjectNames::names_span(&state_map));
    }
    let state = bald_macho_incr_state::ObjectNames::read(&state_map).ok_or("the incremental state is unreadable")?;
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(!cfg!(target_os = "macos"))
        .open(request.output)
        .map_err(|_| "the output cannot be opened")?;
    let loaded = request.context.cache_read().loaded().ok_or("no relink cache")?;
    let output = bald_output_stat::stat_output_file(&file).ok_or("the output cannot be read")?;
    // A restored copy of the output is a new file with the old contents.
    if !bald_input_cache_io::is_loaded_output(
        loaded,
        &output,
        changes.cache.output_restored,
        request.context.cache_read().cache_path(),
    ) {
        return Err("the output changed".into());
    }
    let image = OutputImage::read(&file).ok_or("the output is not an incremental image bald wrote")?;
    let uuid = &image.head[image.uuid_field..image.uuid_field + 16];
    if uuid != state.uuid {
        return Err("the incremental state describes another image".into());
    }
    // The plain-byte proof reads and checks the snapshot itself, and hands
    // it on if it declines without changing it.
    #[cfg_attr(not(unix), expect(unused_mut))]
    let mut declined: Option<Box<Snapshot>> = None;
    #[cfg(unix)]
    if changes.churn.is_none()
        && let Some(result) = bald_macho_patch::incremental::patch(par, &plain, changes, &state, &mut declined)
    {
        phase("patch-plain");
        return result.map_err(Into::into);
    }
    // The general placer reads the state whole (its checksum covers every byte), which is often out of the page
    // cache by the next edit: faulting it in a page at a time took a 10 MB state ~70 ms on macOS. A plain patch
    // reads only the names: rust-analyzer's state is 120 MB, and reading it ahead took the plain patch from 17
    // to 70 ms. So with the output's tables, which a patched output's clone has out of the cache. An advisory
    // read the checksum's threads then fault behind beat `madvise`, which reads alone before it returns (82
    // against 100 ms of rust-analyzer's patch-load, cold), given from another thread.
    bald_macho_incr_read_ahead::read_ahead_apart(&state_file, state_map.len() as u64, request.output);
    let state = StateView::parse(par, &state_map).ok_or("the incremental state is unreadable")?;
    let mut snapshot = match declined {
        Some(snapshot) => *snapshot,
        None => bald_macho_patch_snapshot_ahead::read(&snapshot_path).ok_or("no patch snapshot")?,
    };
    if snapshot.generation != loaded.generation {
        return Err("the patch snapshot describes another cache generation".into());
    }
    if uuid != snapshot.uuid {
        return Err("the patch snapshot describes another image".into());
    }
    // Use the same candidate spelling and order as the full writer.
    let entry = request
        .entry
        .map(|name| {
            bald_macho_core::entry_candidates(name, request.static_executable)
                .into_iter()
                .find(|name| {
                    state
                        .global(name)
                        .is_some_and(|g| g.addr != 0 || g.flags & bald_macho_incr_state::GlobalState::ABSOLUTE != 0)
                })
                .ok_or("the recorded entry definition is missing")
        })
        .transpose()?;
    let roots = bald_macho_incr_roots::Roots::new(request.symbols.aliases, request.required);
    let entry_target = entry.as_deref().map(|name| roots.target(name));
    let init_target = request.init.map(|name| roots.target(name));
    phase("patch-load");
    let Changes { objects: changed, removed, mut archives, renamed, unlinked_defines, mut candidates } =
        changed_objects(par, request.context, &state, &snapshot, changes)?;
    // An edit large enough that patching would not beat a full link links in full, which also restores the reserves.
    let changed_bytes: u64 = changed.iter().map(|object| object.data.len() as u64).sum();
    // Object bytes are mostly debug information in a build with it, which a
    // patch never places: the share of the image's placed code the changed
    // objects held decides as well. A Rust release edit rewrites most of the
    // crate's codegen units, under new `.llvm.` names. (Plain data, however
    // much of it, is only copied.)
    let policy = bald_performance_policy::macho::PRODUCTION;
    let code = |flags: u32| flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS != 0;
    let placed: u64 = (0..state.section_count())
        .map(|index| state.section(index))
        .filter(|section| code(section.flags))
        .map(|section| section.cursor)
        .sum();
    let changed_placed: u64 = (changed.iter().map(|object| object.index).chain(removed.iter().copied()))
        .filter(|&index| index < state.object_count())
        .flat_map(|index| state.atoms(index))
        .filter(|atom| code(atom.section_attrs))
        .map(|atom| atom.slot.max(atom.size))
        .sum();
    let data_only = changed.len() == 1
        && bald_macho_incr_data::pays(changed[0].data)
        && changes.files.iter().all(|input| input.read_time.is_some());
    if !data_only && !policy.incremental_patch_pays(changed_bytes, state.object_bytes) {
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::Performance,
            format!(
                "the edit changes {changed_bytes} of {} object bytes, more than a patch pays for",
                state.object_bytes
            ),
        ));
    }
    if !data_only && !policy.incremental_patch_pays_placed(changed_placed, placed) {
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::Performance,
            format!("the edit replaces {changed_placed} of {placed} bytes of placed code, more than a patch pays for"),
        ));
    }
    // Past the share of the image's symbols the policy bounds, the link runs in full. The changed objects alone, read
    // from their symbol tables' load commands, can pass it before they are parsed (a typst decline spent 42 ms there).
    let image_symbols = u64::from(image.symtab.nsyms);
    let pays_symbols = |symbols: u64| {
        if !policy.incremental_patch_pays_symbols(symbols, image_symbols) {
            let why = format!(
                "the objects to place hold {symbols} of the image's {image_symbols} symbols, more than a patch pays for"
            );
            return Err(bald_relink_reason::Decline::new(bald_relink_reason::Kind::Performance, why));
        }
        Ok(())
    };
    if !data_only {
        pays_symbols(changed.iter().map(|object| symbol_count(object.data)).sum())?;
    }
    let maybe_dense =
        cfg!(target_os = "macos") && changed_bytes > 2 << 20 && changed_bytes > u64::from(image.signature.offset) / 4;
    let prepared = if maybe_dense {
        None
    } else {
        bald_output_io::prepare_signed_patch(par, request.output, Some(&file), request.transaction)
            .map_err(|error| format!("the output clone cannot be prepared: {error}"))?
    };
    let mut costed_objects = changed.len();
    // The changed objects' old atoms and the symbol table are read later: have the system fetch them meanwhile.
    let mut ahead: Vec<(u64, u64)> = (changed.iter())
        .flat_map(|object| state.atoms(object.index))
        .filter_map(|atom| Some((image.file_offset(atom.addr)?, atom.slot.max(1))))
        .collect();
    ahead.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for (at, len) in ahead {
        match merged.last_mut() {
            Some((start, run)) if at <= *start + *run + (64 << 10) => {
                *run = (*run).max(at + len - *start);
            }
            _ => merged.push((at, len)),
        }
    }
    merged.push((u64::from(image.symtab.symoff), u64::from(image.symtab.nsyms) * 16));
    bald_macho_incr_read_ahead::read_ranges_apart(&file, merged);
    let old_bytes =
        |address: u64, len: usize| image.file_offset(address).and_then(|at| OutputImage::read_at(&file, at, len));
    let dylibs = (request.context, &image, &request.dylibs);
    // Other images may coalesce with weak exports (MH_WEAK_DEFINES); dyld binds our own weak references (MH_BINDS_TO_WEAK).
    let header_flags = u32::from_le_bytes(image.head[24..28].try_into().unwrap_or_default());
    let split = bald_macho_incr_place::place::Split {
        weak_exports: header_flags & 0x8000 != 0,
        binds_to_weak: header_flags & 0x1_0000 != 0,
        data_const: (request.data_const)(image.head.arch()),
        dead_strip: request.split.dead_strip || state.has_lto_definitions, // LTO implies it.
        ..request.split
    };
    let policy = (request.hidden_archives, request.no_inits, request.dylibs.platform);
    let parse = |changed: &[Changed]| bald_macho_incr_changed::parse(par, changed, policy, &image.head);
    let parsed = parse(&changed)?;
    if let Some(name) = bald_macho_incr_exports::hidden_export(request.symbols.exported, &parsed) {
        return Err(format!("{name} is exported but hidden, which a full link warns about").into());
    }
    if let Some(name) = bald_macho_incr_exports::unrecorded_alias(request.symbols.aliases, &state, &parsed) {
        return Err(format!("a changed object names the alias {name}").into());
    }
    let required: Vec<_> = roots.required().chain(entry_target).chain(init_target).collect();
    // A name the link must define (an alias target, an exported name) that
    // nothing defined would now select the member that defines it.
    if let Some(name) = required.iter().find(|&&name| {
        state.global(name).is_none_or(|global| global.definer.is_none())
            && (unlinked_defines.contains(name)
                || candidates.iter().any(|candidate| candidate.defines.iter().any(|defined| defined == name)))
    }) {
        return Err(format!("{name} is required, and a member the link left out now defines it").into());
    }
    let reachability = bald_macho_incr_changed::selection::check(
        par,
        &state,
        &changed,
        &parsed,
        &removed,
        ((request.context, &snapshot, changes, &renamed), &archives),
        &required,
        !candidates.is_empty(),
    )?;
    phase("patch-selection");
    // A retry consumes the previous parse. Newly selected archive members
    // and transitive pulls are costed before parsing the full new closure.
    enum Round<T> {
        Ready(Vec<Changed>, T),
        Retry(Vec<Changed>),
    }
    let mut round = Round::Ready(changed, parsed);
    // The symbols of every round's objects, each round's placed anew.
    let mut placed_symbols = 0;

    let mut flat_providers = rustc_hash::FxHashMap::default();
    let mut new_imports = rustc_hash::FxHashMap::default();
    let (mut mini, changed) = loop {
        let changed = match &round {
            Round::Ready(changed, _) | Round::Retry(changed) => changed,
        };
        if changed.len() != costed_objects {
            bald_macho_incr_pull::costed(changed.iter().map(|o| o.data.len() as u64).sum(), state.object_bytes)?;
            costed_objects = changed.len();
        }
        let before = (changed.len(), new_imports.len());
        let (mut changed, objects) = match round {
            Round::Ready(changed, objects) => (changed, objects),
            Round::Retry(changed) => {
                // As for the first round: the pulled objects' symbol tables can refuse them before they are parsed.
                pays_symbols(changed.iter().map(|object| symbol_count(object.data)).sum())?;
                let objects = parse(&changed)?;
                (changed, objects)
            }
        };
        // Placing costs a patch per symbol, and an edit's closure can hold few objects but many
        // symbols: rustc moving a unit's definitions into members the image never linked.
        let symbols: u64 = objects.iter().map(|object| object.symbols.len() as u64).sum();
        pays_symbols(symbols)?;
        placed_symbols += symbols;
        bald_macho_incr_pull::rounds_pay(placed_symbols, image_symbols)?;
        match bald_macho_incr_place::place::prepare(
            par,
            image.head.arch(),
            &changed,
            objects,
            &state,
            split,
            &old_bytes,
            &new_imports,
            &removed,
            &|name| entry_target == Some(name) || init_target == Some(name),
            &|name| roots.requires(name),
            (request.symbols.exported, request.symbols.unexported),
        ) {
            Ok(mini) => {
                if request.stats {
                    let (objects, total) = (changed.len(), image.symtab.nsyms);
                    bald_timing::report(format_args!(
                        "bald: patch closure: {objects} objects, {symbols} of {total} symbols"
                    ));
                }
                break (mini, changed);
            }
            Err(bald_macho_incr_place::place::Refusal::Fail(reason)) => return Err(reason),
            Err(bald_macho_incr_place::place::Refusal::More { pull, mut imports, lost }) => {
                // A member an archive gained is selected by what it defines: a new name, or one rustc moved out of a lost or rewritten codegen unit.
                let (wanted, defines) = link_candidates(
                    &mut candidates,
                    (&snapshot, &mut archives),
                    (&imports, &lost),
                    &mut changed,
                    &state,
                )?;
                let needed = wanted.iter().chain(&imports);
                bald_macho_incr_imports::check_left_out(par, dylibs, state.left_out_dylibs(), needed)?;
                if !wanted.is_empty() {
                    bald_macho_incr_imports::unexported(par, dylibs, &wanted, &wanted)?;
                    imports.retain(|name| !defines.contains(name));
                }
                if let Some(name) = imports.iter().find(|name| unlinked_defines.contains(*name)) {
                    return Err(format!("{name} is newly needed, and a member the link left out defines it").into());
                }
                if !imports.is_empty() {
                    bald_macho_incr_changed::check_archive_imports(
                        par,
                        request.context,
                        &snapshot,
                        changes,
                        &archives,
                        &renamed,
                        &imports,
                    )?;
                    let optional = if header_flags & 0x80 == 0 {
                        state
                            .imports()
                            .enumerate()
                            .filter(|(index, _)| state.strong_import_users(*index) != 0)
                            .map(|(_, import)| import.name.to_owned())
                            .collect()
                    } else {
                        Vec::new()
                    };
                    let resolved = bald_macho_incr_imports::resolve(
                        par,
                        request.context,
                        &image,
                        &request.dylibs,
                        &imports,
                        &optional,
                    )?;
                    new_imports.extend(resolved.imports);
                    flat_providers.extend(resolved.providers);
                }
                // Only the definers of what live atoms refer to: the objects' records list every
                // reference, dead code's too, and following those pulled hundreds of typst's objects
                // of which a full link keeps nothing more. What the pulled objects need in turn, the
                // next round finds.
                let present: rustc_hash::FxHashSet<usize> =
                    (changed.iter()).map(|object| object.index).chain(removed.iter().copied()).collect();
                let pull: Vec<usize> = pull.into_iter().filter(|index| !present.contains(index)).collect();
                changed.extend(bald_macho_incr_pull::load_objects(par, request.context, &state, &pull, &renamed)?);
                if (changed.len(), new_imports.len()) == before {
                    return Err("the dependency closure made no progress".into());
                }
                round = Round::Retry(changed);
            }
        }
    };
    phase("patch-closure");
    let inputs = ((request.context, &snapshot, changes, &renamed[..]), &archives[..]);
    let edited = (&changed[..], &mini.objects[..], reachability);
    bald_macho_incr_changed::selection::settled(par, &state, inputs, &required, &removed, edited)?;
    phase("patch-retained");
    if let Some(candidate) =
        (candidates.iter()).find(|candidate| candidate.linked.is_none() && candidate.selection_unknown)
    {
        return Err(format!("whether a full link selects {}, which nothing needs, is not known", candidate.name).into());
    }
    bald_macho_incr_objc::prepare(&mut mini, &state, &new_imports)?;
    if let Some((requested, selected)) = request.entry.zip(entry.as_deref()) {
        for name in bald_macho_core::entry_candidates(requested, request.static_executable) {
            if name == selected {
                break;
            }
            if mini.names.find(name.as_bytes()).is_some_and(|name| mini.globals.contains_key(&name)) {
                return Err("a newly defined symbol changes entry-point selection".into());
            }
        }
    }
    let mut added_optional = if !new_imports.is_empty() || mini.declared_imports.values().any(|&weak| weak) {
        bald_macho_incr_imports::policy::prepare(
            (request.context, &request.dylibs, &flat_providers),
            request.no_weak_imports,
            &image,
            &state,
            &mut mini,
        )?
    } else {
        Vec::new()
    };
    let mut uses: rustc_hash::FxHashMap<usize, (i64, i64)> = rustc_hash::FxHashMap::default();
    for &object in mini.old.recorded().chain(&mini.removed) {
        for (import, weak, live) in state.import_declarations(object) {
            let delta = uses.entry(import).or_default();
            delta.0 -= i64::from(live);
            delta.1 -= i64::from(!weak);
        }
    }
    for (import, live, strong) in bald_macho_incr_next::mini_import_uses(par, &mini, &state) {
        let delta = uses.entry(import).or_default();
        delta.0 += i64::from(live);
        delta.1 += i64::from(strong);
    }
    let newly_used: Vec<String> = uses
        .iter()
        .filter(|(index, (delta, _))| *delta > 0 && state.import_users(**index) == 0)
        .map(|(&index, _)| state.import_at(index).name.to_owned())
        .collect();
    if !newly_used.is_empty() {
        bald_macho_incr_changed::check_archive_imports(
            par,
            request.context,
            &snapshot,
            changes,
            &archives,
            &renamed,
            &newly_used,
        )?;
    }
    let (strengths, released) = bald_macho_incr_imports::strength::update(
        par,
        (request.context, &request.dylibs, &flat_providers),
        request.no_weak_imports,
        &image,
        &state,
        &mut mini,
        &uses,
        &mut added_optional,
        &|name| roots.requires(name),
    )?;
    let (released_cells, released) = (released.cells(&state), released.names(&state));
    let mut slots = bald_macho_incr_slots::allocate(&mut mini, &state, &|name| {
        std::str::from_utf8(name).is_ok_and(|name| state.import(name).is_some())
    })?;
    bald_macho_incr_imports::validate_types(
        par,
        request.context,
        &image,
        &request.dylibs,
        &slots,
        &state,
        &new_imports,
        &flat_providers,
    )?;
    let selector_delta = bald_macho_incr_next::selector_deltas(&mini, &state);
    if selector_delta.values().any(|&delta| delta < 0) {
        for selector in state.objc_slots() {
            if selector_delta.get(&selector.stub).is_some_and(|&delta| i64::from(selector.users.live) + delta <= 0) {
                return Err("a selector stub is no longer used".into());
            }
        }
    }
    if header_flags & 0x10000 != 0 {
        for (name, address) in bald_macho_incr_weak_stubs::read(&image, &file).ok_or("weak stubs cannot be proved")? {
            let Some(id) = mini.names.find(&name) else {
                continue;
            };
            if !mini.hidden_weak.contains(&id)
                && std::str::from_utf8(&name)
                    .ok()
                    .and_then(|name| state.global(name))
                    .is_some_and(|global| global.flags & bald_macho_incr_state::GlobalState::WEAK != 0)
            {
                mini.imports.weak_stub.insert(id, address);
            }
        }
    }
    phase("patch-place");
    let borrowed_inputs: Vec<_> = if changes.files.iter().all(|input| input.read_time.is_some()) {
        changes.files.iter().map(|input| input.data).collect()
    } else {
        Vec::new()
    };
    let mut relocated =
        bald_macho_incr_tables::relocate::relocate(par, &mini, &image, request.optimize_hints, &borrowed_inputs)?;
    let (writes, fixups) = bald_macho_incr_imports::contents(&slots, &image)?;
    let mut replaced_fixups =
        bald_macho_incr_body::repair(&mini, &state, &image, &mut relocated, entry_target, init_target)?;
    replaced_fixups.extend(slots.iter().filter_map(|slot| match slot {
        NewSlots::Local(LocalSlot { source: LocalSource::Symbol { .. }, got, .. }) => Some((got.at, got.at + 8)),
        NewSlots::Local(_) | NewSlots::Import(_) | NewSlots::Objc { .. } => None,
    }));
    replaced_fixups.extend(released_cells.iter().map(|&cell| (cell, cell + 8)));
    relocated.writes.extend(bald_macho_incr_import_release::cleared(&image, &released_cells)?);
    let fixup_ranges = if replaced_fixups.is_empty() {
        std::borrow::Cow::Borrowed(&mini.old_ranges)
    } else {
        let mut ranges = mini.old_ranges.clone();
        ranges.extend(replaced_fixups);
        std::borrow::Cow::Owned(ranges)
    };
    if slots.iter().any(|slot| slot.objc().is_some()) {
        relocated.writes.extend(bald_macho_incr_objc::emit::geometry(&mini, &image)?);
    }
    relocated.writes.extend(writes);
    relocated.fixups.extend(fixups);
    relocated.fixups.sort_unstable_by_key(|&(at, _)| at);
    phase("patch-relocate");

    let linkedit = image.segment("__LINKEDIT").ok_or("the image has no __LINKEDIT")?;
    if !linkedit.fileoff.is_multiple_of(bald_macho_incr_image::overlay::PAGE) {
        return Err("the image's link-edit data does not start a page".into());
    }
    // The body's writes stay below the link-edit data, which is rebuilt after them.
    let mut overlay = Overlay::new(&file, linkedit.fileoff);
    // Lay the new atoms down, merged into runs first, so that whole pages need not be read: the reserve this patch
    // fills, from each section's old cursor, held nothing, so the gaps between its atoms are zeroed; elsewhere only
    // writes that touch merge.
    let fresh: Vec<(u64, u64)> = (0..state.section_count())
        .filter_map(|index| {
            let section = state.section(index);
            // New selector references go before the old ones, in room taken
            // from the section before: nothing after them is reserve.
            if mini.out_secs[index].addr != section.addr {
                return None;
            }
            let from = image.file_offset(section.addr + section.cursor)?;
            let to = from + mini.cursors[index].saturating_sub(section.cursor);
            (section.offset != 0 && to > from).then_some((from, to))
        })
        .collect();
    let in_fresh = |from: u64, to: u64| fresh.iter().any(|&(start, end)| start <= from && to <= end);
    let mut writes: Vec<(u64, &[u8])> = relocated
        .borrowed
        .iter()
        .map(|&(at, bytes)| (at, bytes))
        .chain(relocated.writes.iter().map(|(at, bytes)| (*at, bytes.as_slice())))
        .collect();
    writes.sort_by_key(|(at, _)| *at);
    let spans: Vec<(u64, u64)> = (writes.iter()).map(|(at, bytes)| (*at, bytes.len() as u64)).collect();
    bald_macho_incr_clear::fill(&image, &mut overlay, &state, &mini, &spans)?;
    overlay.preload(par, &spans).ok_or("the output cannot be read")?;
    let mut run: Vec<u8> = Vec::new();
    let mut run_at = 0;
    let mut borrowed_end = None;
    for (at, bytes) in writes {
        if let Some(end) = borrowed_end.take()
            && at > end
            && at - end <= 4096
            && in_fresh(end, at)
        {
            overlay.zero(end, at - end).ok_or("a fresh gap lies outside the file")?;
        }
        if bytes.len() >= 1 << 20 {
            if !run.is_empty() {
                let end = run_at + run.len() as u64;
                overlay.write(run_at, &run).ok_or("a new atom lies outside the file")?;
                run.clear();
                if at > end && at - end <= 4096 && in_fresh(end, at) {
                    overlay.zero(end, at - end).ok_or("a fresh gap lies outside the file")?;
                }
            }
            overlay.write_borrowed(at, bytes).ok_or("a new atom lies outside the file")?;
            borrowed_end = Some(at + bytes.len() as u64);
            continue;
        }
        let end = run_at + run.len() as u64;
        let joins = !run.is_empty() && (at == end || (at > end && at - end <= 4096 && in_fresh(end, at)));
        if !joins && !run.is_empty() {
            overlay.write(run_at, &run).ok_or("a new atom lies outside the file")?;
            run.clear();
        }
        if run.is_empty() {
            run_at = at;
        }
        // Writes never overlap; a gap within a run is fresh reserve.
        run.resize((at - run_at) as usize, 0);
        run.extend_from_slice(bytes);
    }
    if !run.is_empty() {
        overlay.write(run_at, &run).ok_or("a new atom lies outside the file")?;
    }
    bald_macho_incr_clear::pad_frames(&image, &mut overlay, &state, &mini)?;
    let weak_imports = if state.has_weak_dylib_exports {
        bald_macho_incr_imports::imported_weak(
            par,
            request.context,
            &image,
            &request.dylibs,
            &relocated.fixups,
            &flat_providers,
        )?
    } else {
        rustc_hash::FxHashSet::default()
    };
    // Dormant cached exports may still hold their provider ordinal. Once used,
    // chained bindings must coalesce weak definitions just like a cold link.
    if image.dyld_info.is_none() && header_flags & 0x80 != 0 && !weak_imports.is_empty() {
        for (_, fixup) in &mut relocated.fixups {
            if let bald_macho_incr_tables::relocate::Fixup::Bind { name, ordinal, .. } = fixup
                && weak_imports.contains(name)
            {
                *ordinal = -3;
            }
        }
        for slot in &mut slots {
            if let NewSlots::Import(import) = slot
                && weak_imports.contains(&import.name)
            {
                import.ordinal = -3;
            }
        }
        for name in &weak_imports {
            if let Some(id) = mini.names.find(name) {
                mini.import_ordinal.insert(id, bald_macho_ids::DylibOrdinal::from_raw(-3));
            }
        }
    }
    let mut dyld = match image.dyld_info {
        _ if image.static_image => bald_macho_incr_linkedit::linkedit::Dyld::Static,
        Some(info) => {
            let read = |(offset, size): (u32, u32)| {
                OutputImage::read_at(&file, u64::from(offset), size as usize).ok_or("the dyld info cannot be read")
            };
            if info.lazy_bind.1 != 0 {
                return Err("the image has lazy binds".into());
            }
            let old_bind = read(info.bind)?;
            let (rebase, bind) = bald_macho_incr_tables::classic::restream(
                &image,
                &read(info.rebase)?,
                &old_bind,
                &fixup_ranges,
                &relocated.fixups,
                &strengths,
            )?;
            let (weak_bind, needed) = bald_macho_incr_tables::weak::restream(
                &image,
                &read(info.weak_bind)?,
                &old_bind,
                &mini.old_ranges,
                &fixup_ranges,
                &relocated.fixups,
                &weak_imports,
            )?;
            bald_macho_incr_tables::weak::mark_header(&image, &mut overlay, needed)?;
            bald_macho_incr_linkedit::linkedit::Dyld::Classic { rebase, bind, weak_bind }
        }
        None => {
            if header_flags & 0x10000 != 0 || !weak_imports.is_empty() {
                let retained_weak = state.imports().enumerate().any(|(index, import)| {
                    (import.ordinal() == -3 || (import.ordinal() != 0 && import.weak_definition()))
                        && i64::from(state.import_users(index)) + uses.get(&index).map_or(0, |d| d.0) > 0
                });
                bald_macho_incr_tables::weak::mark_header(
                    &image,
                    &mut overlay,
                    retained_weak || !weak_imports.is_empty(),
                )?;
            }
            let mut chained = OutputImage::read_at(&file, u64::from(image.chained.offset), image.chained.size as usize)
                .ok_or("the chained fixups cannot be read")?;
            bald_macho_incr_chain_imports::forget(&mut chained, &released)?;
            bald_macho_incr_tables::fixups::rechain(
                &mut chained,
                &image,
                &mut overlay,
                &fixup_ranges,
                &relocated.fixups,
                &strengths,
            )?;
            bald_macho_incr_linkedit::linkedit::Dyld::Chained(chained)
        }
    };
    bald_macho_incr_tables::unwind::rewrite(par, &mini, &image, &mut overlay, &relocated.frames)?;
    bald_macho_incr_import_release::check_unwind(&image, &mut overlay, &released_cells)?;
    phase("patch-body");
    let (trie_at, trie_len) = bald_macho_incr_linkedit::linkedit::export_trie(&image);
    // Borrowed from the image's map: an unchanged trie is only looked up.
    let (map, read);
    let trie: &[u8] = match overlay.map() {
        Some(mapped) if (trie_at as usize).checked_add(trie_len).is_some_and(|end| end <= mapped.len()) => {
            map = mapped;
            &map[trie_at as usize..trie_at as usize + trie_len]
        }
        _ => {
            read = OutputImage::read_at(&file, trie_at, trie_len).ok_or("the export trie cannot be read")?;
            &read
        }
    };
    let weak_names = || bald_macho_incr_imports::weak_exports(par, dylibs, state.left_out_dylibs());
    let exports = bald_macho_incr_exports::rewrite(
        par,
        &bald_macho_incr_exports::Request {
            trie,
            mini: &mini,
            state: &state,
            exported: request.symbols.exported,
            unexported: request.symbols.unexported,
            every_name: request.split.keep_all_globals,
            aliases: request.symbols.aliases,
            base: image.base(),
            weak_defines: header_flags & 0x8000 != 0,
            flat: crate::coalescing::flat(request, &image),
        },
        state.has_weak_dylib_exports.then_some(&weak_names as &dyn Fn() -> _),
    )?
    .filter(|_| !image.static_image); // A static image exports nothing.
    let trie_bytes = exports.as_ref().map(|exports| exports.trie.as_slice());
    crate::coalescing::check(request, &image, &state, &mini, trie_bytes.unwrap_or(trie), trie)?;
    phase("patch-exports");
    let has_weak_exports = if let Some(exports) = &exports {
        let (weak, strong) = (exports.weak, &exports.overrides);
        // Classic images name their strong overrides in the weak-bind
        // stream, as a full link does from its exports.
        if state.has_weak_dylib_exports
            && let bald_macho_incr_linkedit::linkedit::Dyld::Classic { weak_bind, .. } = &mut dyld
        {
            *weak_bind = bald_macho_incr_tables::weak::redefine(weak_bind, strong)?;
        }
        let overrides = !strong.is_empty();
        let bytes = overlay.read(24, 4).ok_or("the Mach-O header cannot be read")?;
        let flags = u32::from_le_bytes(bytes.try_into().unwrap());
        let flags = (flags & !0x8000) | if weak || overrides { 0x8000 } else { 0 };
        overlay.write(24, &flags.to_le_bytes()).ok_or("weak export header flags cannot be updated")?;
        weak
    } else {
        state.has_weak_exports
    };
    // Exporting a weak definition also means the image binds to weak symbols,
    // even when no relocation happens to reference that definition.
    let flags = overlay.read(24, 4).ok_or("the Mach-O header cannot be read")?;
    let flags = u32::from_le_bytes(flags.try_into().unwrap());
    if has_weak_exports && !image.static_image {
        overlay.write(24, &(flags | 0x1_0000).to_le_bytes()).ok_or("weak export header flags cannot be updated")?;
    }
    let added_optional = bald_macho_incr_imports::policy::rewrite(
        par,
        (request.context, &request.dylibs, &flat_providers),
        &image,
        &state,
        &mini,
        &uses,
        &mut overlay,
        &added_optional,
    )?;
    phase("patch-tables");
    let mut overlay = overlay.into_linkedit().ok_or("the image's link-edit data does not start a page")?;
    let tail = bald_macho_incr_linkedit::linkedit::rebuild(
        par,
        &file,
        &image,
        &mut overlay,
        &mini,
        &state,
        &renamed,
        &dyld,
        request.symbols,
        &slots,
        trie_bytes,
        &strengths,
        &weak_imports,
        &flat_providers,
        &uses,
        &released,
    )?;
    phase("patch-linkedit");
    let signature = bald_macho_incr_sign::sign(par, &file, &image, &mut overlay, &tail, &mut snapshot.unsigned_hashes)?;
    phase("patch-sign");

    // Every change is proven: write it.
    let dense = cfg!(target_os = "macos")
        && tail.code_limit > 2 << 20
        && overlay.changed().map(|(_, bytes)| bytes.len() as u64).sum::<u64>() > tail.code_limit / 4;
    let replacement = if dense {
        drop(prepared);
        bald_output_io::fresh_signed_patch(request.output, request.transaction).map(Some)
    } else {
        bald_macho_patch::patch::stage(request.output, &file, (request.transaction, prepared), Some(cache_path))
    }
    .map_err(|error| format!("the output cannot be staged: {error}"))?;
    let source = &file;
    let file = replacement.as_ref().unwrap_or(source);
    let dirty = bald_output_clone::write_pages(
        file,
        source,
        overlay.changed().map(|(index, page)| (index * bald_macho_incr_image::overlay::PAGE, page)),
        tail.code_limit,
        &signature.bytes,
        dense,
        &signature.zeros,
    )
    .map_err(|error| format!("cannot write the signed patch: {error}"))?;
    #[cfg(not(unix))]
    if !relocated.borrowed.is_empty() {
        return Err("a borrowed patch input cannot be proved unchanged here".into());
    }
    #[cfg(unix)]
    if !relocated.borrowed.is_empty() && !bald_macho_patch::patch::borrowed_inputs_unchanged(request.context, changes) {
        return Err("a borrowed patch input changed before publication".into());
    }
    bald_input_cache_store::settle_written(request.cache, request.transaction.resolve(request.output));
    request.transaction.publish(par).map_err(|error| format!("the output cannot be published: {error}"))?;
    bald_elf_replace_churn::commit_changes_with_state(par, request.cache, changes, &dirty, None);

    // The state and snapshot the next patch reads, written after the link.
    let new_uuid: [u8; 16] = OutputImage::read_at(file, image.uuid_field as u64, 16)
        .and_then(|bytes| bytes.try_into().ok())
        .ok_or("the new UUID cannot be read")?;
    bald_macho_incr_churn::update_snapshot(&mut snapshot, changes, &archives, &renamed);
    snapshot.uuid = new_uuid;
    // The next state is built after the link: it copies every name.
    let (retained_output, retained_cache) = (request.output.to_owned(), cache_path.to_owned());
    request.context.defer(move |par, context| {
        // APFS pushes a written file's dirty pages as it closes (8 ms for
        // rust-analyzer's): close the published file after the link.
        drop(replacement);
        bald_macho_incr_next::replace_placed_records(&mut snapshot, &mini);
        let record = move |par: &bald_par::Par| {
            let next = StateView::parse(par, &state_map).map(|state| {
                let mut next = bald_macho_incr_next::next_state(
                    &state,
                    &mini,
                    &changed,
                    &renamed,
                    &slots,
                    new_uuid,
                    tail.strings_used,
                );
                if !strengths.is_empty() {
                    for import in &mut next.imports {
                        if let bald_macho_incr_state::ImportKind::Ordinary { weak, .. } = &mut import.kind
                            && let Some(&strength) = strengths.get(&import.name)
                        {
                            *weak = strength;
                        }
                    }
                }
                bald_macho_incr_import_release::forget_entries(&mut next, &released);
                next.has_weak_exports = has_weak_exports;
                for import in &mut next.imports {
                    if let bald_macho_incr_state::ImportKind::Ordinary { weak_definition, .. } = &mut import.kind {
                        *weak_definition |= weak_imports.contains(import.name.as_bytes());
                    }
                }
                next.optional_dylibs.extend(added_optional);
                next.optional_dylibs.sort_unstable();
                next.optional_dylibs.dedup();
                next
            });
            let next = next.map(|next| next.encode(par));
            // Nothing reads the mapped state again but the comparison below: let it be written in place.
            drop(state_file);
            // Most of the state is as it was: write only what changed.
            let saved = next.and_then(|next| bald_output_clone::replace_changed(&state_path, &state_map, &next).ok());
            if saved.is_none() {
                let _ = std::fs::remove_file(&state_path);
            }
            if snapshot.save(&snapshot_path).is_none() {
                let _ = std::fs::remove_file(&snapshot_path);
            }
        };
        bald_output_clone::warm(&retained_output);
        bald_output_clone::cleanup::with_retention(
            par,
            context.mac_cleanup_executor(),
            |par| bald_output_retain::retain(par, &retained_output, &retained_cache),
            record,
        );
    });
    Ok(())
}

/// The symbols an object's symbol table holds, by its load command alone;
/// none where it cannot be read, as the parse then finds.
fn symbol_count(data: &[u8]) -> u64 {
    let Ok(header) = bald_macho_read::read_header(data) else { return 0 };
    let Ok(mut commands) = bald_macho_read::command_iter(data, &header) else { return 0 };
    (commands.find(|(_, command, _)| command.cmd == bald_macho_types::LC_SYMTAB))
        .and_then(|(_, _, bytes)| Some(u64::from(u32::from_le_bytes(bytes.get(12..16)?.try_into().ok()?))))
        .unwrap_or(0)
}
