//! The re-placing PE incremental patch: changed objects are laid out again
//! within the image, in their old slots or its reserves, and the image's
//! base relocations and exception table are rebuilt around them.
pub mod replay;
use bald_pe_incr_emit as emit;
use bald_pe_incr_permissions as policy;
use bald_pe_incr_weak_state::native as weak;

use bald_pe_incr_cold as cold;
use bald_pe_incr_directories::{guid, imports};
use bald_pe_incr_expand as expand;
use bald_pe_incr_guard as guard;
use bald_pe_incr_image::image;
use bald_pe_incr_model::{ObjectState, Resolved};
use bald_pe_incr_place::place;
use bald_pe_incr_pull as pull;
use bald_pe_incr_state::state::{State, name_key};
use bald_pe_incr_tables::headers::Headers;
use std::collections::BTreeMap;
/// Why a patch cannot apply, and the changed objects the next full link
/// should record in detail.
pub struct Miss {
    pub kind: bald_relink_reason::Kind,
    pub cause: bald_relink_reason::Cause,
    pub reason: String,
    pub cold: Vec<String>,
    replay: Option<Vec<bald_pe_incr_live_users::source::Input>>,
}
impl From<String> for Miss {
    fn from(reason: String) -> Self {
        Miss::proof(reason, Vec::new())
    }
}
impl From<expand::Refusal> for Miss {
    fn from(refusal: expand::Refusal) -> Self {
        Miss { kind: refusal.kind, cause: refusal.cause, ..Miss::proof(refusal.reason, refusal.cold) }
    }
}
impl Miss {
    fn proof(reason: String, cold: Vec<String>) -> Self {
        Miss {
            kind: bald_relink_reason::Kind::Proof,
            cause: bald_relink_reason::Cause::Other,
            reason,
            cold,
            replay: None,
        }
    }
}

impl From<&str> for Miss {
    fn from(reason: &str) -> Self {
        reason.to_owned().into()
    }
}

pub struct Patched {
    pub extra_inputs: Vec<bald_input_cache_manifest::Note>,
    pub absolute: Option<bald_pe_incr_source_state::Pending>,
    pub revision: [u8; 16],
    /// The image's changed ranges, and its new length.
    pub writes: Vec<(usize, Vec<u8>)>,
    pub len: usize,
    /// The PDB's writes and new length, when the link has one.
    pub pdb: Option<bald_pe_incr_pdb::PdbWrites>,
    /// The state's new tail and where it starts (`State::tail`).
    pub state: (usize, Vec<u8>),
    /// How many objects it laid out, replayed users included: what a
    /// patch costs by (`bald_pe_incr_files::note_patch`).
    pub objects: usize,
}

#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the patch's inputs")]
fn once<'d, D: AsRef<[u8]>>(
    par: &bald_par::Par,
    encoded: &[u8],
    changed: &'d BTreeMap<String, D>,
    forced: &std::collections::BTreeSet<String>,
    removed: &[String],
    source: &replay::Output<'_, '_>,
    pdb: Option<bald_pe_incr_pdb::PdbInput<'d>>,
    phase: &mut dyn FnMut(&str),
) -> Result<Patched, Miss> {
    let output = source.bytes;
    // Archives a patch reads to pull in new members, mapped once when it
    // needs them; they outlive the objects that borrow them.
    let mut maps: Vec<Option<memmap2::Mmap>> = Vec::new();
    let inputs = bald_pe_incr_pull_source::Inputs::default();
    let mut state = State::decode(encoded).ok_or("the re-placing state is unreadable")?;
    let known = state.objects.len();
    // The relink cache proves the output is the last link's; the state may
    // be older, if a link failed to replace it.
    // Hashed in parallel: outside the cell's initializer, which must not wait on parallel work.
    if source.chunks.get().is_none() {
        let read = source.file.map(bald_parallel_reads::ParallelReads::new);
        let hashes = (read.as_ref())
            .and_then(|reads| {
                image::chunk_hashes_reading(par, output.len(), |buffer, at| reads.read_exact_at(buffer, at).is_ok())
            })
            .unwrap_or_else(|| image::chunk_hashes(par, output));
        let _ = source.chunks.set(hashes);
    }
    let chunks = source.chunks.wait();
    if image::digest_of(output.len(), chunks) != state.image_hash {
        return Err("the re-placing state does not describe the output".into());
    }
    let mut image = image::Image::new(output);
    let headers = Headers::parse(output).ok_or("the output's headers are unreadable")?;
    if !matches!(
        state.machine,
        bald_coff_types::IMAGE_FILE_MACHINE_AMD64
            | bald_coff_types::IMAGE_FILE_MACHINE_ARM64
            | bald_coff_types::IMAGE_FILE_MACHINE_I386
    ) {
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::Capability,
            "re-placing patches support i386, x64 and ARM64 images",
        )
        .into());
    }
    phase("pe-replace-state");
    let empty = expand::empty_object(state.machine);
    // rustc's new codegen-unit objects: objects the patch adds.
    for name in changed.keys() {
        if name.ends_with(".rcgu.o")
            && source.added_units.as_ref().is_none_or(|units| units.contains(name))
            && !state.objects.iter().any(|o| &o.name == name)
            && !state.archives.iter().any(|(path, _)| path == name)
        {
            state.objects.push(pull::fresh_owner(
                name.clone(),
                ObjectState::UNRECORDED,
                bald_pe_incr_model::ObjectOrigin::Loose,
            ));
        }
    }
    // So are the codegen units a rebuilt archive gained (rustc repartitioning
    // an rlib's units after an edit) that the current selection names.
    if let Some(selected) = source.selected.as_ref() {
        let known: rustc_hash::FxHashSet<&str> = state.objects.iter().map(|o| o.name.as_str()).collect();
        let fresh: Vec<String> = selected
            .owner_names()
            .filter(|name| {
                !known.contains(name)
                    && name.ends_with(".rcgu.o)")
                    && name.rsplit_once('(').is_some_and(|(archive, _)| {
                        changed.contains_key(archive) && state.archives.iter().any(|(path, _)| path == archive)
                    })
            })
            .map(str::to_owned)
            .collect();
        for name in fresh {
            state.objects.push(pull::fresh_owner(
                name,
                ObjectState::UNRECORDED,
                bald_pe_incr_model::ObjectOrigin::ArchiveMember,
            ));
        }
    }
    let needs_guid_order = pdb.is_none() && state.guid_imports.is_some();
    let admitted =
        bald_pe_incr_selection_order::begin(&mut state, source.cache, source.selected.as_ref(), needs_guid_order)?;
    let (mut found, archives, gone, selection_proven, moved) =
        expand::changed_objects(par, &state, changed, source.selected.as_ref(), (&source.proved, source.budget))?;
    // A unit the selection dropped must have left its archive, which the
    // patch removes; one still there but unselected would stay linked.
    if !admitted.dropped.iter().all(|owner| gone.contains(owner)) {
        return Err(Miss::proof("a codegen unit left the selection but not its archive".into(), Vec::new()));
    }
    if admitted.needs_current_selection && !selection_proven {
        return Err(Miss::proof("a reordered namespace needs a current selection".into(), Vec::new()));
    }
    inputs.complete(&state, &mut found, removed, &source.removed_paths)?;
    let change = if archives.is_empty() {
        weak::ArchiveChange::Unchanged
    } else if selection_proven {
        weak::ArchiveChange::Proven
    } else {
        weak::ArchiveChange::Unproven
    };
    weak::selection(state.binding_root, change, source.selected.as_ref())?;
    if selection_proven {
        source.selected.as_ref().unwrap().refresh_guid(&mut state);
    }
    for name in forced {
        let oi = state
            .objects
            .iter()
            .position(|o| &o.name == name)
            .ok_or("an affected replay user has no recorded owner")?;
        if found.iter().any(|&(index, _)| index == oi) {
            continue;
        }
        let bytes = changed.get(name).ok_or("an affected replay user is missing")?.as_ref();
        if bald_pe_write_plan::coff_bytes_digest(bytes) != Some(state.objects[oi].digest) {
            return Err("an affected replay user's contents changed".into());
        }
        found.push((oi, bytes));
    }
    // Priced by object: a rebuilt rlib is one changed input, but rustc can
    // repartition hundreds of its codegen units (ruff's 170 units, 160 MiB,
    // patched slower than its full link).
    bald_pe_incr_budget::objects(source.cache, found.len())?;
    phase("pe-replace-expand");
    for (at, digest, selection) in archives {
        state.archives[at].1 = digest;
        if let Some((rest, index)) = selection {
            let path = &state.archives[at].0;
            if let Some(at) = state.indexes.iter().position(|entry| &entry.0 == path) {
                state.update_index(at, rest, index);
            }
        }
    }
    // Compiler PDBs (`/Zi`) the changed objects appended their types to:
    // the PDB update checks each only grew.
    let servers: Vec<(&str, &[u8])> = changed
        .iter()
        .filter(|(path, data)| expand::compiler_pdb(&state, path, data.as_ref()))
        .map(|(path, data)| (path.as_str(), data.as_ref()))
        .collect();
    // With nothing of this link's changed (below), a grown compiler PDB is
    // another link's: the image's PDB holds copies of the types its objects
    // name, not references. Godot's MSVC build shares one `vc140.pdb`
    // among all its objects, and its console wrapper, which selects none of
    // an edited library's changed members, linked in full after every edit.
    // It must still only have grown: a fresh link warns of a damaged one and
    // drops its modules' types.
    #[derive(PartialEq, Eq)]
    enum Changes {
        Unchanged,
        RemovalsOnly,
        Selected,
    }
    let changes = if !found.is_empty() {
        Changes::Selected
    } else if removed.is_empty() && gone.is_empty() {
        Changes::Unchanged
    } else {
        Changes::RemovalsOnly
    };
    if !servers.is_empty() && changes != Changes::Selected {
        if changes == Changes::RemovalsOnly {
            return Err(format!("{} changed, but none of its objects", servers[0].0).into());
        }
        if let Some(pdb) = &pdb {
            let grew = || {
                let reader = bald_pdb_msf::msf::Reader::new(pdb.bytes)?;
                let reader = if let Some(file) = pdb.file { reader.with_file(file) } else { reader };
                let info = reader.stream(par, 1)?.ok_or_else(|| anyhow::anyhow!("the PDB has no info stream"))?;
                bald_pdb_incremental_servers::unchanged_modules(par, (&reader, &info), &servers)
            };
            grew().map_err(|error| Miss::from(format!("{error:#}")))?;
        }
    }
    let pdb = pdb.map(|pdb| bald_pe_incr_pdb::PdbInput { servers: &servers, ..pdb });
    if changes == Changes::Unchanged {
        // Rebuilt inputs whose objects are all unchanged: nothing to write.
        state.revision = bald_cache_generation::fresh();
        return Ok(Patched {
            extra_inputs: Vec::new(),
            absolute: None,
            revision: state.revision,
            writes: Vec::new(),
            len: output.len(),
            pdb: None,
            state: state.tail(),
            objects: 0,
        });
    }
    let mut objects: Vec<_> = found
        .iter()
        .map(|&(index, data)| {
            bald_coff::CoffObject::parse(state.objects[index].name.clone(), data)
                .map(|object| (index, object))
                .map_err(|_| Miss::from("a changed object no longer parses"))
        })
        .collect::<Result<_, _>>()?;
    // Removed codegen units and archive members: objects now defining nothing.
    let removed: Vec<usize> =
        removed.iter().filter_map(|name| state.objects.iter().position(|o| &o.name == name)).chain(gone).collect();
    for index in removed {
        let object = bald_coff::CoffObject::parse(state.objects[index].name.clone(), &empty)
            .map_err(|_| Miss::from("cannot make an empty object"))?;
        objects.push((index, object));
        state.objects[index].remove();
    }
    state.in_patch = objects.iter().map(|(index, _)| *index).collect();
    // Say so before pulling members for a selection the patch must work out again.
    if bald_pe_incr_selection_order::stale(par, &state, &objects, source.cache, selection_proven, needs_guid_order) {
        return Err(bald_relink_reason::Decline::because(
            bald_relink_reason::Cause::ArchiveSelectionChanged,
            "archive selection dependencies changed",
        )
        .into());
    }
    let ordered_users = bald_pe_incr_ordered::affected(par, &mut state, &objects)?;
    if !ordered_users.is_empty() {
        let mut miss = Miss::from("ordered contributors need their current sources");
        miss.replay = Some(
            ordered_users
                .into_iter()
                .map(|oi| {
                    bald_pe_incr_live_users::source::Input::recorded(&state, oi)
                        .ok_or("ordered contributor has no recorded source")
                })
                .collect::<Result<_, _>>()?,
        );
        return Err(miss);
    }
    let cold: Vec<String> = objects
        .iter()
        .filter(|(index, _)| state.objects[*index].detail.is_none())
        .map(|(index, _)| state.objects[*index].name.clone())
        .collect();
    weak::seed_cold(&mut state, &objects, source.cache)?;
    bald_pe_incr_root_patch::private::prepare(par, &mut state, &objects)?;
    let mut cold_given_up = Vec::new();
    let mut retired = rustc_hash::FxHashSet::default();
    let names = (!cold.is_empty()).then(|| cold::NameIndex::new(par, &state));
    for (index, object) in &objects {
        if state.objects[*index].detail.is_none()
            && let Some(names) = &names
        {
            let rebuilt =
                cold::detail(par, &state, *index, object, names).map_err(|reason| Miss::proof(reason, cold.clone()))?;
            retired.extend(rebuilt.gone.iter().copied());
            state.add_all(rebuilt.gone.into_iter().map(|key| (key, Resolved::Gone)).collect());
            cold_given_up.extend(rebuilt.given_up.into_iter().map(|pin| (*index, pin)));
            state.objects[*index].detail = Some(rebuilt.detail);
            state.objects[*index].ranges.clear();
        }
    }
    if names.is_some() {
        phase("pe-replace-cold");
    }
    // Members a full link would add now: the changed objects' new needs, and
    // names they gave up that something else still uses.
    let (mut given_up, mut comdats) = pull::given_up(par, &state, &objects);
    let (cold_comdats, cold_plain) = pull::split_comdats(par, &state, &objects, cold_given_up);
    comdats.extend(cold_comdats);
    match pull::provide::stand_ins(par, &mut state, output, &objects, &comdats, pdb.is_some()) {
        Ok(verified) => verified.install(),
        Err(reason) => return Err(Miss::proof(reason, cold)),
    }
    given_up.extend(cold_plain.into_iter().map(|pin| (pin.key, pin)));
    let new_references = pull::new_references(par, &state, &objects);
    // A selection the frontend proved (`selection_proven`) is the full
    // link's, member for member: it pulls nothing new, and no library's
    // first definer of a new reference is a member the image lacks, or it
    // would have selected that member. Parsing every archive again to find
    // so read gigabytes of Debug libraries' member headers.
    if !selection_proven && (pull::needed(par, &state, &objects, &given_up) || !new_references.is_empty()) {
        maps.extend(state.archives.iter().map(|(path, _)| {
            if changed.contains_key(path) {
                return None;
            }
            let file = std::fs::File::open(path).ok()?;
            // SAFETY: a read-only map of an input the relink cache proved
            // unchanged; the patch only reads it.
            unsafe { memmap2::Mmap::map(&file) }.ok()
        }));
        // Their own paths: `pull_all` adds to `state`.
        let paths: Vec<(String, [u8; 16])> = state.archives.clone();
        let reads: Vec<(&str, &[u8])> = (paths.iter().zip(&maps))
            .filter_map(|((path, _), map)| {
                let data: &[u8] = match changed.get(path) {
                    Some(data) => data.as_ref(),
                    None => map.as_deref()?,
                };
                Some((path.as_str(), data))
            })
            .collect();
        // Debug libraries' indexes run to millions of names: parse them in
        // parallel, keeping their order.
        use bald_par::ParIteratorExt as _;
        use rayon::prelude::*;
        let archives: Vec<(&str, bald_coff_archive::Archive<'_>)> = par
            .into_iter(reads)
            .filter_map_par(|par, (path, data)| Some((path, bald_coff_archive::Archive::parse(par, data).ok()?)))
            .collect();
        if let Some(reason) = pull::shadowed(&state, &archives, &new_references) {
            return Err(Miss::proof(reason, cold));
        }
        let linked = state.objects.len();
        pull::pull_all(par, &mut state, &archives, &mut objects, &given_up, &inputs)?;
        // A pulled member's reference to a moved name may fetch its new definer.
        if !moved.is_empty() && state.objects.len() > linked {
            return Err(Miss::proof("a member a patch pulls in may select by a moved index entry".into(), cold));
        }
        phase("pe-replace-pull");
    }
    let retiring = match pull::drop::dropped(par, &state, &objects, |key| {
        bald_pe_incr_pseudo_live::lifecycle::managed(&state, key)
    }) {
        Ok(retiring) => retiring,
        Err(reason) => return Err(Miss::proof(reason, cold)),
    };
    state.vacated = pull::vacated(&state, &objects, &given_up);
    // Each given-up name's first definer among the changed objects, in one
    // pass: searching the objects per name took ruff's repartitioned units
    // 1.8 s each attempt.
    let mut definers: rustc_hash::FxHashMap<u128, usize> = rustc_hash::FxHashMap::default();
    if !given_up.is_empty() {
        for (index, object) in &objects {
            for s in &object.symbols {
                if s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0 {
                    let key = name_key(object.symbol_name(s));
                    if given_up.contains_key(&key) {
                        definers.entry(key).or_insert(*index);
                    }
                }
            }
        }
    }
    for (key, pin) in given_up {
        let Some(&index) = definers.get(&key) else {
            // Native archive extraction ran first. Generated aliases whose
            // real provider disappeared now require their exact ledger replay.
            if bald_pe_incr_pseudo_live::lifecycle::managed(&state, key) {
                continue;
            }
            return Err(Miss::proof(
                format!(
                    "a changed object no longer defines the name it had at {:#x}, which something else uses",
                    pin.rva
                ),
                cold,
            ));
        };
        if let Some(detail) = &mut state.objects[index].detail
            && !detail.pinned.iter().any(|p| p.key == key)
        {
            detail.pinned.push(pin.clone());
            state.moved.insert(key, pin);
        }
    }
    // A current, proven selection orders the new objects as a full link
    // does, and the GUID is hashed in that order (`guid::hashed`).
    if needs_guid_order && state.objects.len() > known && !selection_proven {
        return Err(Miss::proof("a new object changes the build ID a full link hashes".into(), cold));
    }
    let mut binding_plan =
        bald_pe_incr_absolute::plan::build(&mut state, &objects, source.cache, &mut image, &headers)?;
    bald_pe_incr_selection_order::prepare(
        par,
        &mut state,
        &objects,
        source.cache,
        selection_proven,
        needs_guid_order,
        &mut binding_plan.bindings.pending,
    )?;
    let weak = weak::prepare(
        par,
        &mut state,
        &objects,
        source.cache,
        &mut binding_plan.bindings.pending,
        source.weak_duplicate_diagnostics,
    )?;
    let headers = binding_plan.headers.as_ref().unwrap_or(&headers);
    let new_headers = bald_pe_incr_sections::prepare(&mut state, &objects, &mut image, headers)?;
    let headers = new_headers.as_ref().unwrap_or(headers);
    let ordered_headers =
        bald_pe_incr_ordered::project(par, &mut state, &objects, headers, &mut image).map_err(|reason| {
            let mut miss = Miss::from(reason);
            miss.replay = bald_pe_incr_ordered::moved::fallback(&state);
            miss
        })?;
    let headers = ordered_headers.as_ref().unwrap_or(headers);
    let tls_headers = if state.ordered.as_ref().is_some_and(|g| g.active.tls()) {
        None
    } else {
        bald_pe_incr_metadata::template::prepare(par, &mut state, headers, &objects, &mut image)?
    };
    let headers = tls_headers.as_ref().unwrap_or(headers);
    bald_pe_incr_symtab::refresh_bounds(&mut state);
    let tables = Tables {
        cache: source.cache,
        weak,
        invariants: binding_plan.invariants,
        selection_proven,
        absolute: binding_plan.bindings,
        headers,
        chunks,
        retired,
        retiring,
    };
    finish(par, state, objects, tables, image, source.append_import_dlls, pdb, phase)
        .map(|mut patched| {
            patched.extra_inputs = inputs.take_notes();
            patched
        })
        .map_err(|mut miss| {
            if miss.cold.is_empty() {
                miss.cold = cold;
            }
            miss
        })
}
/// What `finish` needs besides the state and objects: the image's headers,
/// its chunk hashes (`image::chunk_hashes`), and the names the patch
/// retires.
struct Tables<'a, 'cache> {
    cache: bald_input_cache_state::CacheRead<'cache>,
    weak: Option<Box<weak::Prepared>>,
    invariants: Vec<u64>,
    selection_proven: bool,
    absolute: bald_pe_incr_absolute::Prepared,
    headers: &'a Headers,
    chunks: &'a [u128],
    retiring: rustc_hash::FxHashSet<u32>,
    retired: rustc_hash::FxHashSet<u128>,
}
/// Lay the changed objects out, emit them, and rebuild the image's tables
/// and the PDB.
#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the patch's tables")]
fn finish(
    par: &bald_par::Par,
    mut state: State,
    objects: Vec<(usize, bald_coff::CoffObject<'_>)>,
    mut tables: Tables<'_, '_>,
    mut image: image::Image<'_>,
    append_import_dlls: bool,
    pdb: Option<bald_pe_incr_pdb::PdbInput<'_>>,
    phase: &mut dyn FnMut(&str),
) -> Result<Patched, Miss> {
    let laid_out = objects.len();
    // What the changed objects refer to is used from now on, by them. A
    // definition only objects of this patch refer to may move freely.
    let alias_names = if pdb.is_some() {
        bald_pe_incr_pdb::alias_edits(&state, &objects).apply(&mut tables.retired)
    } else {
        Vec::new()
    };
    let auto_scope_changes = bald_pe_incr_pseudo_live::scope::refer(par, &mut state, &objects)?;
    let auto_definitions = bald_pe_incr_pseudo_live::definitions::prepare(
        &mut state,
        &objects,
        &tables.absolute.prior,
        &tables.absolute.values,
    )?;
    replay::bindings(&state, &auto_definitions.keys())?;
    replay::bindings(&state, &tables.absolute.replay)?;
    for &(key, value) in &tables.absolute.values {
        if state.resolve_key(key) != Some(value) {
            state.add(key, value);
        }
    }
    let prior_auto_bindings: Vec<_> = auto_scope_changes
        .iter()
        .copied()
        .filter(|&key| state.resolve_key(key).is_some() && !tables.absolute.value_is_unchanged(key))
        .collect();
    replay::bindings(&state, &prior_auto_bindings)?;
    // Lay every changed object out first, so each may refer to the others'
    // new definitions.
    let mut private = bald_pe_incr_root_patch::private::prepare(par, &mut state, &objects)?;
    let mut layouts = Vec::with_capacity(objects.len());
    let mut root_values = tables.absolute.replay.clone();
    tables.retired.extend(tables.absolute.values.iter().map(|&(key, _)| key));
    // Placement keeps each `$` section a reflow does not in its suffix order
    // (`bald_pe_incr_suffix_order`), among the sections of the objects it
    // does not lay out again.
    let in_patch = &state.in_patch;
    bald_pe_incr_suffix_order::begin(&mut state.suffix_runs, |owner| in_patch.contains(&(owner as usize)));
    let records = bald_pe_incr_unwinds::Records::new(&state, &image);
    let (unwinds, image_bytes) = (|start, end| records.within(start, end), |at, len| image.read(at, len));
    for (position, (index, object)) in objects.iter().enumerate() {
        let invariants = tables.invariants.get(position).copied();
        let placed = place::place(par, &mut state, *index, object, invariants, &unwinds, &image_bytes);
        let layout = placed.map_err(|refusal| {
            let mut miss = Miss::from(refusal.reason);
            // Every moving binding's users, or none if any is unprovable.
            miss.replay = (!refusal.bindings.is_empty())
                .then(|| {
                    let mut inputs = Vec::new();
                    for &key in &refusal.bindings {
                        inputs.extend(bald_pe_incr_live_users::source::request(&state, key)?);
                    }
                    Some(inputs)
                })
                .flatten();
            miss
        })?;
        state.note_placed(*index, &layout.detail);
        tables.retired.extend(layout.gone_names.iter().copied());
        let defined = (layout.gone_names.iter().map(|&key| (key, Resolved::Gone)))
            .chain(
                layout
                    .new_names
                    .iter()
                    .map(|(name, rva, out, _)| (name_key(name), Resolved::Defined { rva: *rva, out: *out })),
            )
            .collect();
        bald_pe_incr_root_patch::define_all(&mut state, defined, &mut root_values);
        layouts.push(layout);
    }
    phase("pe-replace-layout");
    let mut auto_changed = auto_definitions.apply::<false>(&mut state)?;
    auto_changed.extend(bald_pe_incr_pseudo_live::definitions::propagate(
        &mut state,
        layouts
            .iter()
            .flat_map(|layout| layout.new_names.iter().map(|(name, _, _, _)| name_key(name)))
            .chain(tables.absolute.values.iter().filter_map(|&(key, value)| (value != Resolved::Gone).then_some(key))),
    )?);
    root_values.extend(auto_changed.iter().copied());
    private.extend(bald_pe_incr_root_patch::private::bindings(&mut state, &objects, &layouts)?);
    root_values.extend(private.iter().copied());
    let mut aliases = auto_changed;
    aliases.extend(bald_pe_incr_root_patch::aliases::update(
        &mut state,
        private.into_iter().chain(tables.absolute.values.iter().map(|&(key, _)| key)).chain(layouts.iter().flat_map(
            |layout| {
                layout.gone_names.iter().copied().chain(layout.new_names.iter().map(|(name, _, _, _)| name_key(name)))
            },
        )),
    )?);
    bald_pe_incr_root_patch::private::sync(&mut state, &objects, &mut layouts)?;
    phase("pe-replace-bindings");
    policy::check(&mut state, &objects, &layouts, tables.headers, &mut image)?;
    let moved = bald_pe_incr_ordered::moved::Moved::read(&state, tables.headers, &image)?;
    bald_pe_incr_ordered::content::aggregate(&state, tables.headers, &mut image)?;
    bald_pe_incr_ordered::clear(&state, tables.headers, &mut image)?;
    let synthetic_outputs = bald_pe_incr_pseudo_live::definitions::live_outputs(&state);
    bald_pe_incr_symtab::retire_bounds(&mut state, &objects, &layouts, &synthetic_outputs)?;
    let removed = image::merged(
        layouts
            .iter()
            .flat_map(|layout| {
                layout.old_ranges.iter().copied().chain(layout.placed.iter().map(|p| {
                    let start = state.outputs[p.out as usize].rva + p.off;
                    (start, start + p.capacity)
                }))
            })
            .chain(moved.ranges())
            .collect(),
    );
    phase("pe-replace-checks");
    let at = tables.headers.directory_at(1);
    let directory = |image: &image::Image<'_>| image.read(at, 8).map(|d| d.into_owned());
    let before = directory(&image);
    let mut bases = Vec::new();
    let mut auto_lifecycle = bald_pe_incr_pseudo_live::lifecycle::prepare(
        &mut state,
        auto_scope_changes.into_iter().chain(auto_definitions.keys()),
        tables.cache,
        &mut tables.absolute.pending,
        |owner, base| {
            objects.iter().zip(&layouts).find_map(|((index, _), layout)| {
                (*index == owner as usize).then(|| layout.detail.pinned.iter().any(|pin| pin.key == base))
            })
        },
    )?;
    if !tables.retiring.is_empty() {
        // Invalidate both the thunk and cell bindings. Only the cells
        // have entries in the loader's import table.
        let mut gone = Vec::new();
        for (key, entry) in state.importable.entries() {
            if tables.retiring.contains(&entry.spec())
                && let Some(Resolved::Address(rva)) = state.resolve_key(key)
            {
                if !entry.is_thunk() {
                    auto_lifecycle.retired_slots.push((key, rva));
                }
                tables.retired.insert(key);
                gone.push((key, Resolved::Gone));
            }
        }
        state.add_all(gone);
    }
    bald_pe_incr_directories::retire::imports(&mut state, tables.headers, &mut image, &auto_lifecycle.retired_slots)?;
    tables.retired.extend(auto_lifecycle.retired_slots.iter().map(|&(key, _)| key));
    tables.retired.extend(auto_lifecycle.changed.iter().copied());
    aliases.extend(auto_lifecycle.changed);
    let mut auto_requests = auto_lifecycle.requests;
    let imports::Bound { imports: imported, headers: import_headers } = imports::bind(
        &mut state,
        tables.headers,
        &objects,
        &layouts,
        &mut image,
        &mut bases,
        &mut auto_requests,
        append_import_dlls,
    )?;
    let headers = import_headers.as_ref().unwrap_or(tables.headers);
    let iat_bounds = if !auto_lifecycle.retired_slots.is_empty() || !imported.is_empty() {
        bald_pe_incr_symtab::refresh_iat(&mut state, headers, &image)?
    } else {
        Vec::new()
    };
    replay::bindings(&state, &iat_bounds)?;
    aliases.extend(iat_bounds);
    aliases.extend(auto_definitions.apply::<true>(&mut state)?);
    if pdb.is_none()
        && state.guid_imports.is_some()
        && !tables.selection_proven
        && (directory(&image) != before || !auto_lifecycle.retired_slots.is_empty())
    {
        return Err(bald_relink_reason::Decline::because(
            bald_relink_reason::Cause::NewImportChangesBuildId,
            "a new import changes the build ID a full link hashes",
        )
        .into());
    }
    if !imported.is_empty()
        && let Some(guard) = &mut state.guard
    {
        for (name, rva, _) in &imported {
            if state
                .importable
                .names
                .binary_search_by_key(&name_key(name), |entry| entry.0)
                .is_ok_and(|at| !state.importable.entry(at).is_thunk())
            {
                let start = u32::try_from(*rva).map_err(|_| "import slot RVA exceeds u32")?;
                let width = if state.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 { 4 } else { 8 };
                guard.slots.push((start, start.checked_add(width).ok_or("import slot extent exceeds u32")?));
            }
        }
        guard.merge_slots();
    }
    aliases.extend(bald_pe_incr_pseudo_live::imports::activate(&mut state, &auto_requests)?);
    aliases.extend(bald_pe_incr_root_patch::aliases::update(
        &mut state,
        imported.iter().map(|(name, _, _)| name_key(name)),
    )?);
    phase("pe-replace-imports");
    weak::finish(tables.weak.take(), &mut state, &layouts, &objects, &mut aliases, &mut root_values)?;
    let mut changed = guard::prepare(&mut state, &objects, &layouts, headers, &mut image)?;
    if let Some(guard) = state.guard.as_ref().filter(|g| !g.pending.is_empty()) {
        let bindings = imported
            .iter()
            .map(|(name, _, _)| name_key(name))
            .chain(layouts.iter().flat_map(|l| l.new_names.iter().map(|(name, _, _, _)| name_key(name))));
        changed.extend(bindings.filter(|key| guard.pending.contains_key(key)));
    }
    aliases.extend(bald_pe_incr_root_patch::aliases::update(&mut state, changed.iter().copied())?);
    let pseudo = bald_pe_incr_pseudo_live::prepare(par, &mut state, &objects, &layouts)?;
    if let Some(plan) = &pseudo {
        for (key, old, new) in plan.binding_changes() {
            if old != new {
                changed.push(key);
            }
        }
    }
    changed.extend(aliases);
    replay::bindings(&state, &changed)?;
    if !root_values.is_empty() || !imported.is_empty() || !changed.is_empty() {
        bald_pe_incr_root_patch::apply(
            &state,
            headers,
            &mut image,
            root_values
                .into_iter()
                .chain(imported.iter().map(|(name, _, _)| name_key(name)))
                .chain(changed.iter().copied()),
        )?;
    }
    phase("pe-replace-roots");
    let overlay =
        bald_pe_incr_symtab::prepare(par, &state, headers, &objects, &layouts, image.base(), state.guard.is_some())?;
    let numbers = bald_pe_incr_pdb::section_numbers(&state, headers);
    phase("pe-replace-place");
    let mut code = bald_pe_incr_refs::CodeReferences::default();
    let mut pdata = Vec::new();
    // Clear all freed slots before writing: other objects may claim them.
    for layout in &layouts {
        emit::clear(&state, layout, headers, &mut image)?;
    }
    for ((index, object), layout) in objects.iter().zip(&layouts) {
        let emitted = emit::emit(&state, (&numbers, headers), object, layout, &layouts, &mut image)?;
        // Refresh only changed flags; unchanged data dependencies must not
        // force another sort of the image's code-address proofs.
        match state.code.data_objects.binary_search(&(*index as u64)) {
            Ok(at) if !emitted.private_data => {
                state.code.data_objects.remove(at);
            }
            Err(at) if emitted.private_data => {
                state.code.data_objects.insert(at, *index as u64);
            }
            _ => {}
        }
        bases.extend(emitted.bases);
        code.append(emitted.code);
        pdata.extend(emitted.pdata);
    }
    if !code.entry.is_empty() || !code.retained.is_empty() {
        state.code.append(code);
        state.code.normalize();
    }
    for layout in &layouts {
        emit::jumps(&state, layout, &mut image)?;
    }
    let any_moved = moved.any();
    moved.write(&state, &mut image, &mut bases)?;
    if any_moved {
        phase("pe-replace-moved");
    }
    if let Some(plan) = pseudo {
        bald_pe_incr_pseudo_live::write(&mut state, plan, &mut image)?;
    }
    phase("pe-replace-emit");
    bald_pe_incr_metadata::rewrite(&mut state, headers, &objects, &layouts, &mut image)?;
    bald_pe_incr_metadata::guard::rewrite(&state, headers, &mut image)?;
    bald_pe_incr_directories::pdata::rewrite(&mut state, headers, &mut image, &removed, &pdata)?;
    bald_pe_incr_directories::relocs::rewrite(par, headers, &mut image, &removed, &bases)?;
    let mut debug_bindings = tables.absolute.debug_bindings(&imported);
    if pdb.is_some() && state.pseudo.is_some() {
        let publics = bald_pe_incr_pseudo_live::definitions::publics(&state, &objects);
        debug_bindings.to_mut().extend(publics.values);
        tables.retired.extend(publics.retired);
    }
    if pdb.is_some() && state.symtab_policy.first().copied().unwrap_or(0) & 8 != 0 {
        debug_bindings.to_mut().extend(bald_pe_incr_symtab::public_bounds(&state));
        tables.retired.extend(bald_pe_incr_symtab::public_names().into_iter().map(name_key));
    }
    use bald_pe_incr_symtab::Plan;
    match &overlay {
        Plan::Fixed { .. } if debug_bindings.is_empty() => phase("pe-symbols-fixed"),
        Plan::Absent => (),
        Plan::Fixed { .. } | Plan::Rebuild(_) => phase("pe-symbols-refresh"),
    }
    bald_pe_incr_symtab::apply(overlay, &state, headers, &objects, &layouts, &debug_bindings, &mut image)?;
    phase("pe-replace-tables");
    if state.symtab_policy.first().is_some_and(|flags| flags & 1 != 0) {
        state.symbol_shapes.resize(state.objects.len(), [0; 16]);
    }
    for ((index, object), layout) in objects.iter().zip(&layouts) {
        state.objects[*index].digest = bald_pe_write_plan::coff_content_digest(object);
        (state.objects[*index].discarded_comdats, state.objects[*index].contents_comdats) = layout.comdats;
        if state.symtab_policy.first().is_some_and(|flags| flags & 1 != 0) {
            state.symbol_shapes[*index] = bald_pe_incr_symbol_policy::symbol_shape(object);
        }
    }
    let sections = bald_pe_incr_directories::relocs::changed_sections(headers, &image);
    let pdb = pdb
        .map(|pdb| {
            bald_pe_incr_pdb::update(
                par,
                &state,
                headers,
                &objects,
                &layouts,
                &mut image,
                &pdb,
                sections.as_deref(),
                &tables.retired,
                bald_pe_incr_pdb::Bindings {
                    aliases: &alias_names,
                    publics: &debug_bindings,
                    common: &tables.absolute.common_changes,
                },
                phase,
            )
        })
        .transpose()?;
    let mut next_states: rustc_hash::FxHashMap<usize, Vec<u8>> =
        pdb.as_ref().map(|p| p.states.iter().cloned().collect()).unwrap_or_default();
    for ((index, _), mut layout) in objects.into_iter().zip(layouts) {
        if let Some(next) = next_states.remove(&index) {
            layout.detail.pdb_state = next;
        }
        state.objects[index].detail = Some(layout.detail);
    }
    // Without a PDB, a hashed CodeView GUID is the one a full link of these
    // objects hashes.
    if pdb.is_none()
        && let Some(guid) = guid::hashed(&state)
        && let Some(at) = guid::offset(image.base(), headers)
    {
        image.write(at, &guid)?;
    }
    image.discard_unchanged_pages();
    let _ = image.refresh_pe_checksum()?;
    state.image_hash = image.digest(par, tables.chunks);
    let (writes, len) = image.into_writes();
    state.revision = bald_cache_generation::fresh();
    Ok(Patched {
        extra_inputs: Vec::new(),
        absolute: tables.absolute.pending,
        revision: state.revision,
        writes,
        len,
        pdb,
        state: state.tail(),
        objects: laid_out,
    })
}
impl From<bald_relink_reason::Decline> for Miss {
    fn from(reason: bald_relink_reason::Decline) -> Self {
        Self { kind: reason.kind, cause: reason.cause, ..Miss::proof(reason.detail, Vec::new()) }
    }
}
