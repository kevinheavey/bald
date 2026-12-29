//! Re-placing: a PE relink that patches changed objects into the output and
//! PDB where they were, from the state the last link kept.
use bald_input_cache_io::stat_path;
use bald_pe_driver_relink_commit::{Commit, commit};
use bald_pe_incr_files::{state_check_path, state_path, uses_paths};
use bald_pe_relink_input::InputBytes;
use std::path::Path;

/// The output's chunk hashes, computed once and shared by the attempts.
pub type Chunks = std::sync::Arc<bald_par::Once<Vec<u128>>>;

#[expect(clippy::too_many_arguments, reason = "the link's Par, context and request, and the attempt's state")]
pub fn replace(
    par: &bald_par::Par,
    mut c: Commit<'_, '_, '_, '_, '_>,
    changed: &std::collections::BTreeMap<String, InputBytes>,
    removed: &[String],
    snapshot: Option<&[u8]>,
    preloaded: Option<Vec<u8>>,
    timer: &mut bald_timing::Timer,
    (selected, proved, chunks): (
        Option<bald_pe_incr_selection::Selected>,
        &std::sync::Arc<bald_pe_incr_expand::Proved>,
        &Chunks,
    ),
) -> Result<bald_error_core::Result<()>, bald_pe_incremental::incremental::Miss> {
    if !bald_env::pe_replace() {
        return Err("re-placing is off (BALD_INTERNAL_TEST_PE_REPLACE=0)".into());
    }
    let started = std::time::Instant::now();
    // The full link drops these sections from, and applies `--wrap`'s
    // renames to, every object; the patch reads changed objects as they are.
    if !c.request.options.discard_sections.is_empty() || !c.request.wrap.is_empty() {
        return Err("re-placing applies neither /DISCARD-SECTION nor --wrap".into());
    }
    // A glob keeps every definition it matches, new ones included. The patch
    // knows the kept names one by one.
    if c.request.gc_sections && !c.request.options.include_glob.is_empty() {
        return Err("--undefined-glob with --gc-sections is not re-placed".into());
    }
    let Some((state_path, state)) = state_path(c.context.cache_read()).and_then(|path| {
        preloaded.or_else(|| bald_pe_incr_files::read_state(par, c.context.cache_read())).map(|state| (path, state))
    }) else {
        return Err("the re-placing state is missing".into());
    };
    if c.request.options.eager_auto_import() && bald_pe_incr_container::recorded_pseudo(&state) != Some(true) {
        return Err("auto-import link lacks its runtime source ledger".into());
    }
    let (generation, revision) = c
        .context
        .cache_read()
        .loaded()
        .map(|loaded| loaded.pe_identity())
        .filter(|(generation, _)| *generation != Default::default())
        .ok_or("the cache generation is unavailable")?;
    if bald_pe_incr_state::state::State::recorded_generation(&state) != Some(generation) {
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::State,
            "the re-placing state belongs to another cache generation",
        )
        .into());
    }
    if bald_pe_incr_state::state::State::recorded_revision(&state) != Some(revision) {
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::State,
            "the re-placing state belongs to another committed PE update",
        )
        .into());
    }
    // A GNU `--defsym name=target` renames every reference to `name`, even
    // where an object defines it; a changed object, read as it is, would bind
    // to that definition. Without one both names resolve alike.
    if !c.request.lld() && !c.request.defsym_aliases.is_empty() {
        let recorded = bald_pe_incr_state::state::State::decode(&state).ok_or("the re-placing state is unreadable")?;
        let resolve = |name: &str| recorded.resolve(name.as_bytes());
        for (name, target) in c.request.defsym_aliases {
            if resolve(name).is_none_or(|found| Some(found) != resolve(target)) {
                return Err(format!("an object defines `{name}`, a --defsym alias, or nothing refers to it").into());
            }
        }
    }
    let snapshot =
        snapshot.filter(|bytes| bald_pe_incremental::incremental::recorded_revision(bytes) == Some(revision));
    // Map the output and PDB: a patch reads only what it changes. The maps
    // close before the commit, which may resize the files.
    let map = |path: &Path, id: bald_input_name::MetadataIdentity| -> Option<(std::fs::File, memmap2::Mmap)> {
        let file = std::fs::File::open(path).ok()?;
        if bald_input_cache_io::stat_file(&file) != Some(id) {
            return None;
        }
        // SAFETY: a read-only map of a file whose identity was just checked;
        // the commit rechecks it before writing.
        let map = unsafe { memmap2::Mmap::map(&file) }.ok()?;
        Some((file, map))
    };
    let (output_file, output) = map(c.request.output(), c.identity).ok_or("the output is missing or changing")?;
    let pdb = match &c.request.options.pdb {
        Some(path) => {
            let unreadable = "the PDB is missing or changing";
            let (_, id) = stat_path(path).ok_or(unreadable)?;
            if bald_pe_incr_files::pdb_outgrown(c.context.cache_read(), id.size) {
                return Err(bald_relink_reason::Decline::new(
                    bald_relink_reason::Kind::Capacity,
                    "the PDB has grown to what a full link makes small again",
                )
                .into());
            }
            Some((path, id, map(path, id).ok_or(unreadable)?))
        }
        None => None,
    };
    timer.phase("pe-replace-map");
    // The use counts the re-placing patch retires the PDB's records by.
    let uses_paths = uses_paths(c.context.cache_read());
    let packed = bald_pe_incr_container::View::parse(&state);
    let packed_uses = packed.as_ref().and_then(|p| p.counts());
    // Mapped: a patch reads only the counts it changes.
    let uses: Option<Vec<memmap2::Mmap>> = if packed_uses.is_some() {
        None
    } else {
        (uses_paths.iter().flatten())
            .map(|path| {
                let file = bald_input_cache_io::open_regular::<false>(path).ok()?;
                // SAFETY: a read-only map of a state file only Bald writes; it
                // closes before the commit rewrites the file.
                unsafe { memmap2::Mmap::map(&file) }.ok()
            })
            .collect()
    };
    let source_path = (c.request.options.pdb_source_path.as_ref()).map(|p| bald_input_file_name::of_path(p));
    // The PDB's large streams are read from its file, not through the map
    // (see `bald_pdb_msf::msf::Reader::with_file`).
    let input = pdb.as_ref().map(|(_, _, (file, bytes))| bald_pe_incr_pdb::PdbInput {
        bytes,
        file: Some(file),
        page_size: c.request.options.pdb_page_size,
        code_publics: !c.request.lld(),
        coff_groups: c.request.options.lld_link && !c.request.options.lld_mingw,
        uses: packed_uses
            .or_else(|| uses.as_deref().and_then(|uses| Some([&uses.first()?[..], &uses.get(1)?[..]])))
            .map(bald_pdb_uses::uses::UseTables::from_wire),
        source_path: source_path.as_deref(),
        fixed_guid: c.request.build_id().fixed_guid().is_some(),
        servers: &[],
    });
    let gc = c.request.gc_sections;
    let narrow = bald_pe_incr_narrow::patch(
        par,
        &state,
        snapshot,
        changed,
        removed,
        (&output, gc),
        input.as_ref(),
        &mut |name| timer.phase(name),
    );
    let mut next_snapshot = None;
    let patched = if let Some((patched, snapshot)) = narrow {
        if packed.is_some() {
            next_snapshot = Some(snapshot.into());
            c.removes.clear();
        } else if let Some(path) = c.removes.pop() {
            c.saves.push((path, snapshot));
        }
        Ok(patched)
    } else {
        let paths = std::cell::OnceCell::new();
        let resolve = |name: &str| {
            let paths = paths.get_or_init(|| {
                c.request
                    .common
                    .inputs
                    .iter()
                    .filter_map(|input| match &input.kind {
                        bald_args_common::InputKind::File(path) => {
                            Some((bald_input_name::stable_input_name(path).into_owned(), path.to_string()))
                        }
                        bald_args_common::InputKind::ScriptFile(file) => file
                            .path
                            .to_str()
                            .map(|path| (bald_input_name::stable_input_name(path).into_owned(), path.to_owned())),
                        bald_args_common::InputKind::NativeFile(_)
                        | bald_args_common::InputKind::Lib(_)
                        | bald_args_common::InputKind::Framework(_) => None,
                    })
                    .collect::<rustc_hash::FxHashMap<_, _>>()
            });
            paths.get(name).cloned().unwrap_or_else(|| name.to_owned())
        };
        let mut source = bald_pe_incr::replay::Output::new(&output, c.cache.read());
        source.file = Some(&output_file);
        source.append_import_dlls = !c.request.lld();
        source.gnu_ld = !c.request.lld();
        source.weak_duplicate_diagnostics = c.request.diagnose_duplicate_weak();
        source.added_units =
            Some(c.extra_inputs.iter().map(|n| bald_input_name::stable_input_name(&n.path).into_owned()).collect());
        source.removed_paths = c.removed_paths.clone();
        source.selected = selected;
        source.proved = proved.clone();
        source.chunks = chunks.clone();
        // Not where links are compared (`BALD_INTERNAL_REPLACE_SPACING=0`),
        // as for `Costs::stops_patch`.
        if bald_env::replace_spacing() != bald_env::ReplaceSpacing::Off {
            let inputs = (c.request.common.inputs.iter())
                .filter_map(|input| std::fs::metadata(input.kind.file_path()?).ok())
                .map(|metadata| metadata.len())
                .sum();
            source.budget = bald_pe_incr_files::Costs::read(c.context.cache_read()).changed_budget(inputs);
        }
        bald_pe_incr::replay::patch(par, &state, changed, removed, source, input, &resolve, &mut |name| {
            timer.phase(name)
        })
    }
    .map_err(|miss| {
        if miss.kind == bald_relink_reason::Kind::Performance {
            bald_pe_incr_files::note_stopped(c.context.cache_read());
        }
        bald_pe_incremental::incremental::Miss {
            kind: miss.kind,
            cause: miss.cause,
            replace_cause: bald_relink_reason::Cause::Other,
            reason: format!("re-placing: {}", miss.reason),
            changed: miss.cold,
        }
    })?;
    let prefix = packed
        .as_ref()
        .map(|p| {
            p.update_with_snapshot(
                next_snapshot,
                patched.pdb.as_ref().and_then(|p| p.uses.as_ref().map(|t| t.as_wire())),
            )
            .ok_or("packed state update exceeds its proof")
        })
        .transpose()?;
    if let Some(tables) = prefix.as_ref().and_then(|p| p.spill.as_ref()) {
        c.saves.extend(uses_paths.iter().flatten().cloned().zip(tables.iter().cloned()));
    }
    if let Some(rebuilt) = &patched.exports {
        c.side_writes.extend(import_library(c.request, rebuilt)?);
    }
    timer.phase("pe-replace");
    c.len = (patched.len != output.len()).then_some(patched.len as u64);
    drop(output);
    drop(uses);
    c.absolute = patched.absolute;
    c.extra_inputs.extend(patched.extra_inputs);
    c.writes = patched.writes;
    c.revision = patched.revision;
    let mut unmapping = bald_background_drop::BackgroundDrop::default();
    if let (Some((path, id, map)), Some(writes)) = (pdb, patched.pdb) {
        // Unmapping the PDB costs tens of milliseconds, for every page the
        // patch read: let it run beside the commit, which may grow and
        // rename a mapped file but not shrink it.
        if (writes.len as u64) < map.1.len() as u64 {
            drop(map);
        } else {
            unmapping = bald_background_drop::BackgroundDrop::start(map);
        }
        let paths = uses_paths.into_iter().flatten();
        let written = writes.uses.into_iter().flat_map(|t| t.into_wire());
        if packed_uses.is_none() {
            c.tails.extend(paths.zip(written));
        }
        c.pdb = Some((path, id, bald_pe_incremental::incremental::PdbPlan { writes: writes.writes, len: writes.len }));
    }
    // The state's name tables are the full link's; rewrite only the rest,
    // in place, rather than a whole new file of tens of MiB.
    let (at, tail) = patched.state;
    let len = (at + tail.len()) as u64;
    let mut state_writes = prefix.map_or_else(Vec::new, |p| p.writes);
    state_writes.push((at as u64, tail));
    // The state's checksum as the rewrite leaves it, from the bytes read.
    let check = bald_input_cache_check::rewritten_file_check(&state, &state_writes, len)
        .ok_or("cannot check the rewritten re-placing state")?;
    let check_path = state_check_path(c.context.cache_read()).ok_or("the relink cache is unreadable")?;
    c.saves.push((check_path, check.to_le_bytes().to_vec()));
    c.tails.push((state_path, (state_writes, len)));
    let committed = commit(par, &c, timer);
    drop(unmapping);
    if matches!(committed, Ok(Ok(()))) {
        let micros = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
        bald_pe_incr_files::note_patch(c.context.cache_read(), changed.len(), micros);
    }
    committed
}

/// The import library a full link writes for a patch's new exports, if it
/// differs from the one on disk. The patch knows the DLL's name only as the
/// output's: a `.def` file or `/OUTPUTDEF` links in full. So does an EXE that
/// loses its last export, for which a full link writes no library.
fn import_library(
    request: &bald_pe_driver_types::LinkRequest<'_, '_>,
    rebuilt: &bald_pe_incr_export_patch::Rebuilt,
) -> Result<Option<(std::path::PathBuf, Vec<u8>)>, bald_pe_incremental::incremental::Miss> {
    let options = request.options;
    if !options.definitions.is_empty() || options.output_def.is_some() {
        return Err("re-placing: a module-definition file names the exports' DLL".into());
    }
    let Some(path) = options.out_implib.clone().or_else(|| request.default_implib()) else {
        return Ok(None);
    };
    if rebuilt.exports.is_empty() && !request.common.shared {
        return Err("re-placing: the program loses its last export, and its import library with it".into());
    }
    let mingw = rebuilt.mingw || request.ld_lld;
    let bytes = bald_pe_implib::lld_link_import_library(rebuilt.machine, &rebuilt.dll_name, &rebuilt.exports, mingw)
        .map_err(|error| format!("re-placing: the import library: {error}"))?;
    Ok((bald_input_cache_io::read_regular(&path).ok().as_deref() != Some(bytes.as_slice())).then_some((path, bytes)))
}
