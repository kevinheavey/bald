pub mod fallback;
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SYM_CLASS_EXTERNAL, Symbol};
use bald_par::ParIteratorExt;
use bald_pe_incr_model::{ObjectDetail, ObjectOrigin, ObjectState, OutputState, Pinned, Resolved, SectionState};
use bald_pe_incr_record_types::Inputs;
use bald_pe_incr_referenced::fx;
use bald_pe_incr_state::state::{State, name_key};
use bald_pe_write_plan::{Def, NO_RVA, image_base::is_symbol as is_image_base};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
pub fn record(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> State<'static> {
    if inputs.objects.len() <= 16 {
        // Enter the pool once: the short parallel passes otherwise hand off
        // from the metadata thread to a worker separately for each table.
        par.join(|par| record_inner(par, inputs), |_| ()).0
    } else {
        record_inner(par, inputs)
    }
}
fn record_inner(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> State<'static> {
    let p = inputs.prepared;
    let observe = bald_pe_incr_refs::policy::invariants_and_roots;
    let invariants: Vec<_> = if inputs.objects.len() <= 16 {
        inputs.objects.iter().map(observe).collect()
    } else {
        par.iter(inputs.objects).map(observe).collect()
    };
    let public_boundary = invariants.iter().any(|row| row.public_boundary);
    let private_weak = invariants.iter().any(|row| row.private_weak);
    let outputs = p
        .outsecs
        .iter()
        .enumerate()
        .map(|(index, o)| {
            let hidden = p.merged.get(index).is_some_and(Option::is_some);
            // An output section no input filled is not in the image: it has
            // no address, so no room to place anything in.
            let reserve = p.reserves.get(index).filter(|_| o.rva != 0 && !hidden).map_or((0, 0), |r| (r.0, r.0 + r.1));
            OutputState {
                name: o.name.clone(),
                chars: o.chars,
                rva: if hidden { 0 } else { o.rva },
                file_off: if hidden { 0 } else { o.file_off },
                size: if o.rva == 0 || hidden { 0 } else { o.size },
                raw: if o.rva == 0 || hidden { 0 } else { o.raw_size() },
                reserve,
                cursor: reserve.0,
            }
        })
        .collect();
    // Bound each name's external users in `refs`; roots count as many.
    let (refs, undefined) = bald_pe_incr_referenced::referenced(par, inputs);
    // A name nothing refers to undefined, nor roots: no reference fetches
    // an archive member for it, so its definitions select nothing.
    let inert = |name: &[u8]| undefined.binary_search(&fx(name)).is_err();
    // A name no archive offers: no definition or reference of it fetches a
    // member either. Not with auto-import, whose ledger roots names as
    // patches add them.
    let unoffered = |name: &[u8]| {
        !inputs.options.auto_import
            && inputs.offers.absent(name)
            && inputs.importable.names.binary_search_by_key(&name_key(name), |e| e.0).is_err()
    };
    let used_by = |name: &[u8], member: bool| -> Users {
        let hash = fx(name);
        let start = refs.partition_point(|r| r.0 < hash);
        let users = refs[start..].iter().take_while(|r| r.0 == hash);
        let mut count = 0;
        for &(_, object) in users {
            if object == u32::MAX || (count == FEW && !member) {
                return (start as u32, MANY);
            }
            count += 1;
        }
        (start as u32, count)
    };
    let used = |name: &[u8]| used_by(name, false);
    // A local import's pointer (`State::local_imports`).
    let local_import = |name: &[u8], def: &Def| {
        name.starts_with(b"__imp_")
            && def.source().is_none()
            && (inputs.import_thunks.get::<[u8]>(name) != Some(&def.rva))
    };
    let member = |def: &Def| {
        (def.source_object()).is_some_and(|o| inputs.objects.get(o).is_some_and(|o| ObjectOrigin::of(o).on_demand()))
    };
    // The last field's bits: 1 an ANY COMDAT leader, 2 inert, 4 offered by no archive.
    type Named = (u128, Resolved, Users, Option<u32>, u8);
    // Whether a definition is the kept leader of an ANY COMDAT (the first
    // copy in input order wins unless another copy selects by size).
    let any_leader = |name: &[u8], def: &Def| {
        def.source().is_some_and(|(oi, si)| {
            let Some(symbol) = inputs.objects.get(oi).and_then(|o| o.symbols.get(si)) else { return false };
            symbol.section_number > 0
                && matches!(
                    p.comdats.get(oi).and_then(|roles| roles.get(symbol.section_number as usize - 1)),
                    Some(Some(bald_pe_comdat::Comdat::Leader { key, selection }))
                        if selection.is_any() && *key == name
                )
        })
    };
    // Input definitions already carry their exact EXTERNAL source. Only
    // alias resolution can publish that source under another spelling.
    let direct = p.weak_aliases.is_empty() && p.directive_aliases.is_empty();
    let observed = ObservedLock::new(Vec::new());
    let mut names: Vec<Named> =
        bald_pe_incr_root_record::observations::collect(par, inputs.definitions, &observed, |batch, (name, def)| {
            let source = def.source();
            if !direct || public_boundary || source.is_none() {
                batch.observe(inputs.objects, direct, name, *def);
            }
            let out = u32::try_from(def.out.index()).unwrap_or(u32::MAX);
            (
                name_key(name),
                Resolved::Defined { rva: def.rva, out },
                used_by(name, member(def) || local_import(name, def)),
                source.and_then(|(oi, si)| {
                    if direct {
                        return u32::try_from(oi).ok();
                    }
                    let object = inputs.objects.get(oi)?;
                    (object.symbols.get(si)?.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && object.symbol_name(object.symbols.get(si)?) == name)
                        .then(|| u32::try_from(oi).ok())
                        .flatten()
                }),
                u8::from(any_leader(name, def)) | u8::from(inert(name)) << 1 | u8::from(unoffered(name)) << 2,
            )
        });
    names.extend(
        inputs
            .absolutes
            .iter()
            .map(|(name, &value)| (name_key(name), inputs.absolute(name, value), used(name), None, 0)),
    );
    names.extend(inputs.import_slots.iter().map(|(name, &rva)| {
        let name = [b"__imp_".as_slice(), name.as_slice()].concat();
        (name_key(name.as_slice()), Resolved::Address(rva), used_by(name.as_slice(), true), None, 0)
    }));
    names.extend(inputs.import_thunks.iter().map(|(name, &rva)| {
        (name_key(name.as_slice()), Resolved::Address(rva), used_by(name.as_slice(), true), None, 0)
    }));
    let direct_names = names.len();
    // Follow the full resolver's definition/absolute/import precedence.
    let direct = |name: &[u8]| -> Option<Resolved> {
        if let Some(def) = inputs.definitions.get(name) {
            let out = u32::try_from(def.out.index()).unwrap_or(u32::MAX);
            return Some(Resolved::Defined { rva: def.rva, out });
        }
        if let Some(&value) = inputs.absolutes.get(name) {
            return Some(inputs.absolute(name, value));
        }
        if matches!(name, b"__ImageBase" | b"___ImageBase" | b"__image_base__") {
            return Some(Resolved::Address(0));
        }
        let text = name;
        text.strip_prefix(b"__imp_")
            .and_then(|import| inputs.import_slots.get(import))
            .or_else(|| inputs.import_thunks.get(text))
            .map(|&rva| Resolved::Address(rva))
    };
    let next = |name| p.coff_weak_by_source.get(name).or_else(|| p.alternate_by_source.get(name)).copied();
    let mut ends = FxHashMap::default();
    for map in [&p.coff_weak_by_source, &p.alternate_by_source] {
        for (&from, &to) in map {
            let name = if is_image_base(from) { from } else { to };
            let step = |name| match direct(name) {
                None => next(name).ok_or(None),
                found => Err(found),
            };
            if let Some(resolved) = bald_pe_names::chains::end(&mut ends, name, None, step) {
                names.push((name_key(from), resolved, used_by(from, true), None, 0));
            }
        }
    }
    // GNU ld pulls a member for a strong reference to a name only a weak
    // external's default defines; lld-link does not.
    let mut weak_defaults: Vec<u128> = if !p.gnu_ld {
        Vec::new()
    } else {
        (p.coff_weak_by_source.keys())
            .filter(|&&from| {
                // Defined as the alias's default, not by a symbol of its own.
                !is_image_base(from)
                    && inputs.definitions.get(from).is_none_or(|def| {
                        def.source().is_none_or(|(o, s)| {
                            (inputs.objects.get(o)).is_none_or(|object| {
                                (object.symbols.get(s)).is_none_or(|sym| object.symbol_name(sym) != from)
                            })
                        })
                    })
            })
            .map(|from| name_key(from))
            .collect()
    };
    weak_defaults.sort_unstable();
    bald_pe_incr_weak_state::record::retain_defaults(inputs, &mut weak_defaults);
    // The first resolution of a name wins, in the full link's order.
    // Sort keys and ordinals to preserve precedence without moving payloads.
    let mut order: Vec<(u128, usize)> = names.iter().enumerate().map(|(index, entry)| (entry.0, index)).collect();
    par.sort_unstable(&mut order);
    order.dedup_by_key(|entry| entry.0);
    let mut used = vec![0u64; order.len().div_ceil(64)];
    // Planes (`State::any_comdats`): ANY COMDAT leaders, inert names, then
    // names no archive offers when the archives' names are known.
    let words = order.len().div_ceil(64);
    let planes = 2 + usize::from(inputs.offers.known());
    let mut any_comdats = vec![0u64; planes * words];
    let mut referencers = Vec::new();
    let mut referencer_objects = Vec::new();
    let mut overflow = Vec::new();
    for (at, &(_, index)) in order.iter().enumerate() {
        let (start, count) = names[index].2;
        if count != 0 {
            used[at / 64] |= 1 << (at % 64);
        }
        if names[index].4 & 1 != 0 {
            any_comdats[at / 64] |= 1 << (at % 64);
        }
        if names[index].4 & 2 != 0 {
            any_comdats[words + at / 64] |= 1 << (at % 64);
        }
        if names[index].4 & 4 != 0 && planes == 3 {
            any_comdats[2 * words + at / 64] |= 1 << (at % 64);
        }
        if count == MANY {
            let start = start as usize;
            let hash = refs[start].0;
            let group = refs[start..].iter().take_while(|r| r.0 == hash);
            let objects: Vec<u32> = group.map(|r| r.1).collect();
            let rooted = objects.contains(&u32::MAX);
            overflow.push((at as u32, rooted, objects));
        }
        if count != 0 && count != MANY {
            referencers.push((at as u32, referencer_objects.len() as u32));
            let start = start as usize;
            referencer_objects.extend(refs[start..start + count as usize].iter().map(|r| r.1));
        }
    }
    let symtab_policy = bald_pe_incr_symbol_policy::record(
        par,
        inputs.symtab_policy,
        inputs.objects,
        inputs.definitions,
        name_key,
        order
            .iter()
            .filter(|(_, index)| {
                *index < direct_names && matches!(names[*index].1, Resolved::Absolute(_) | Resolved::Address(_))
            })
            .map(|(key, _)| *key),
        inputs.objects.iter().flat_map(|object| {
            object
                .symbols
                .iter()
                .filter(|s| {
                    s.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE
                        && s.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                })
                .map(move |s| name_key(object.symbol_name(s)))
        }),
    );
    let mut names = bald_pe_incr_names::Names::record(order.into_iter().map(|(key, index)| {
        use bald_pe_incr_names::{DefinitionOwner, Entry};
        let resolved = names[index].1;
        if let Resolved::Defined { rva, out } = resolved
            && let Some(owner) = names[index].3.and_then(DefinitionOwner::new)
        {
            return Entry::definition(key, rva, out, owner);
        }
        Entry::unowned(key, resolved)
    }));
    // As the export writer decides it: then every new name is an export.
    let automatic = inputs.options.export_all_symbols
        || (inputs.options.auto_export_all
            && inputs.options.exports.is_empty()
            && (inputs.objects.iter())
                .all(|o| o.directive_values(bald_coff_directive_option::DirectiveOption::Export).next().is_none()));
    let hot: Vec<bool> = inputs.objects.iter().map(|object| inputs.hot.contains(&object.name)).collect();
    let registries = groups(par, inputs);
    let (mut ranges, ordered) = bald_pe_incr_ordered_record::record(par, inputs.objects, p, &hot, &registries);
    let objects: Vec<_> = par
        .iter(inputs.objects)
        .zip(par.iter_mut(&mut ranges))
        .enumerate()
        .map_par(|par, (oi, (object, ranges))| {
            let invariants = &invariants[oi];
            ObjectState {
                origin: ObjectOrigin::of(object),
                name: object.name.clone(),
                digest: inputs.digests[oi],
                invariants: invariants.digest,
                private_weak: invariants.private_weak,
                no_pdb_module: object.lto_summary.is_some() && !inputs.options.gnu_symbols,
                discarded_comdats: bald_pe_incr_refs::policy::comdat_selection_digest(
                    par,
                    object,
                    &p.comdats[oi],
                    |si| p.placements[oi][si].discarded(),
                    |name| inputs.definitions.contains_key(name),
                ),
                contents_comdats: bald_pe_incr_refs::policy::contents_comdats_digest(par, object, &p.comdats[oi]),
                has_directives: bald_pe_incr_refs::policy::directs(object, automatic),
                section_flags: bald_pe_incr_refs::policy::section_flags(
                    (object.sections.iter().zip(&p.placements[oi]).enumerate())
                        .filter(|&(si, (_, place))| !place.dropped() && !object.is_kept_dwarf(si))
                        .map(|(_, (s, place))| (place.out.index() as u32, s.characteristics)),
                ),
                detail: hot[oi].then(|| detail(par, inputs, oi, object)),
                ranges: if hot[oi] { Vec::new() } else { std::mem::take(ranges) },
            }
        })
        .collect();
    let pdata = p.out_index.get(b".pdata".as_slice()).map(|out| {
        let used = p
            .reserves
            .get(out.index())
            .filter(|reserve| reserve.1 != 0)
            .map_or(p.outsecs[out.index()].size, |reserve| reserve.0);
        (u32::try_from(out.index()).unwrap_or(u32::MAX), used)
    });
    let symbol_shapes = if inputs.symtab_policy.first().is_some_and(|flags| flags & 1 != 0) {
        par.iter(inputs.objects).map(bald_pe_incr_symbol_policy::symbol_shape).collect()
    } else {
        Vec::new()
    };
    let mut new_names = bald_pe_incr_export_state::NewNames::new(
        automatic,
        (inputs.objects.iter().filter_map(|o| o.lto_summary.as_deref()).flatten())
            .filter(|name| !inputs.definitions.contains_key(name))
            .map(|name| name_key(name)),
    );
    new_names.undefined = !inputs.unresolved.is_empty();
    if inputs.options.gnu_ld {
        new_names = new_names.by_type(inputs.objects, name_key);
    }
    let kept_aliases = kept_aliases(par, inputs);
    let exporters = exporters(par, inputs, &refs, automatic, &kept_aliases);
    let merges = merges(par, inputs);
    if !inputs.options.auto_import
        && let Some(session) = &inputs.options.replan
    {
        let _ = bald_pe_incr_absolute::record_common(
            par,
            session,
            inputs.options.incremental_generation.0,
            inputs.objects,
            &objects,
            p,
            bald_pe_incr_absolute::Policy {
                allow_multiple: inputs.options.allow_multiple_definition || inputs.options.force_multiple,
                absolute_replaces_common: inputs.options.gnu_ld,
            },
        );
    }
    let weak = private_weak.then(|| bald_pe_incr_weak_state::record::record(par, inputs, &objects)).flatten();
    let mut roots = bald_pe_incr_root_record::record(
        par,
        &bald_pe_incr_root_record::Inputs {
            prepared: inputs.prepared,
            weak: weak.as_ref(),
            definitions: inputs.definitions,
            objects: inputs.objects,
            names: &names,
            merges: &merges,
            absolutes: inputs.absolutes,
            import_slots: inputs.import_slots,
            import_thunks: inputs.import_thunks,
            entry: inputs.entry,
            image: inputs.image,
            rooted: &|name: &[u8]| {
                name == inputs.entry.as_bytes()
                    || p.forced_symbols.contains(&name)
                    || p.export_requests.iter().any(|e| e.name == name || *e.target_name() == name)
                    // A local import's pointer holds its address.
                    || inputs.definitions.contains_key([b"__imp_".as_slice(), name].concat().as_slice())
            },
        },
        &observed.into_inner(),
    );
    if weak.is_none()
        && let Some(order) = bald_pe_incr_selection_order::record(
            par,
            inputs,
            &objects,
            &mut names,
            &|name: &[u8], oi: u32| {
                let hash = fx(name);
                let start = refs.partition_point(|r| r.0 < hash);
                refs[start..].iter().take_while(|r| r.0 == hash).all(|r| r.1 == oi)
            },
            &inert,
            &|at: usize| planes == 3 && any_comdats[2 * words + at / 64] >> (at % 64) & 1 == 1,
        )
    {
        roots.roots.get_or_insert_with(Box::default).selection_order = Some(order);
    }
    State {
        binding_root: weak.as_ref().map_or([0; 16], |proof| proof.root),
        pseudo: None,
        ordered: (!ordered.bytes().is_empty()).then(|| Box::new(bald_pe_incr_ordered_state::Groups::new(ordered))),
        generation: inputs.options.incremental_generation,
        revision: bald_input_cache_format::PeRevision(inputs.options.incremental_generation.0),
        overflow_users: bald_pe_incr_dependencies::encode(overflow),
        symbol_shapes,
        symtab_policy,
        machine: inputs.options.image.machine,
        image_base: inputs.options.image.base,
        // A patch checks the output is this image: the state may outlive it.
        image_hash: bald_pe_incr_image::image::digest(par, inputs.image),
        code: inputs.code.clone(),
        outputs,
        guard: inputs.guard.clone().map(|mut guard| {
            for (name, oi) in inputs.guard_pending.iter().filter(|(name, _)| direct(name).is_none()) {
                guard.pending.entry(name_key(name)).or_default().push(*oi);
            }
            for users in guard.pending.values_mut() {
                users.sort_unstable();
                users.dedup();
            }
            if guard.active.cf() {
                guard.untyped = untyped(par, inputs);
            }
            Box::new(guard)
        }),
        tls_alignments: inputs.tls_alignments.to_vec(),
        dependent_load_flags: inputs.options.dependent_load_flags,
        fail_if_mismatch: Some({
            let mut pairs: Vec<(Vec<u8>, Vec<u8>)> = (inputs.objects.iter())
                .flat_map(|object| object.directive_values(bald_coff_directive_option::DirectiveOption::FailIfMismatch))
                .filter_map(|argument| {
                    let equal = argument.iter().position(|&byte| byte == b'=')?;
                    Some((argument[..equal].to_vec(), argument[equal + 1..].to_vec()))
                })
                .collect();
            pairs.sort_unstable();
            pairs.dedup();
            pairs
        }),
        new_names,
        keeps_dwarf: inputs.options.keep_dwarf,
        exports: Some(Box::new(bald_pe_incr_export_state::Exports::record(
            inputs.objects,
            bald_pe_incr_export_state::Link {
                lld_link: inputs.options.lld_link,
                dll: inputs.options.image.dll,
                machine: inputs.options.image.machine,
                mingw: inputs.options.stdcall.mingw,
                guard_cf: inputs.options.guard_cf,
                other_exports: !inputs.options.exports.is_empty()
                    || inputs.options.export_all_symbols
                    || inputs.options.auto_export_all,
                automatic,
                dll_name: &inputs.options.image.dll_name,
            },
        ))),
        names,
        roots: roots.roots,
        added: bald_pe_incr_names::dynamic::Added::from_sorted(
            roots.added.into_iter().map(bald_pe_incr_names::dynamic::Binding::direct).collect(),
        ),
        used,
        any_comdats,
        content_comdats: content_comdats(par, &p.comdats),
        referencers,
        referencer_objects,
        in_patch: Default::default(),
        patch_comdats: Default::default(),
        shadowed: Vec::new(),
        section_keys: Default::default(),
        selection_dependencies: Default::default(),
        exporters,
        kept_aliases,
        local_imports: local_imports(par, inputs),
        weak_defaults,
        missing_entry: (!inputs.entry.is_empty() && !inputs.definitions.contains_key(inputs.entry.as_bytes()))
            .then(|| name_key(inputs.entry.as_bytes())),
        chain_names: chain_names(inputs),
        // As `codeview_guid_and_digests` mixes them.
        guid_imports: bald_pe_guid_policy::records(inputs.guid_imports, inputs.options),
        guid_imports_updated: false,
        owners: Default::default(),
        load_ranks: Default::default(),
        order_stable: Default::default(),
        placed: Default::default(),
        referenced: Vec::new(),
        undefined: Vec::new(),
        archives: inputs.archives.to_vec(),
        indexes: inputs.indexes.to_vec(),
        updated_indexes: Vec::new(),
        importable: inputs.importable.clone(),
        objects,
        pdata,
        merges,
        suffix_runs: suffix_runs(par, inputs, &registries),
        groups: registries,
        modules: inputs.objects.len(),
        spare_used: 0,
        stand_ins: Vec::new(),
        collected: inputs.options.gc_sections.then(|| bald_pe_incr_live::record::collected(par, inputs)),
        moved: Default::default(),
        vacated: Vec::new(),
        rest_at: 0,
        rest_capacity: 0,
    }
}
type ObservedLock<T> = bald_par::Mutex<T>;

/// Where a name's users are in `referenced`'s list, and how many (or
/// `MANY`).
type Users = (u32, u32);
/// The most referrers recorded for a name, except an archive member's:
/// a patch that leaves those unreferenced must know it (`State::referencers`).
const FEW: u32 = 16;
const MANY: u32 = u32::MAX;
/// (object, name key), sorted, for each weak alias an object gives a name
/// the link resolved to another object, an archive member, or an import all
/// the same.
fn kept_aliases(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> Vec<(u32, u128)> {
    let mut kept: Vec<(u32, u128)> = par
        .iter(inputs.objects)
        .enumerate()
        .flat_map_iter(|(oi, object)| {
            (0..object.symbols.len()).filter_map(move |index| {
                object.weak_fallback_index(bald_coff_types::SymbolId::from_usize_unchecked(index))?;
                let name = object.symbol_name(&object.symbols[index]);
                let loaded = match inputs.definitions.get(name).and_then(|def| def.source_object()) {
                    Some(definer) => definer != oi && ObjectOrigin::of(inputs.objects.get(definer)?).on_demand(),
                    None => {
                        inputs.import_thunks.contains_key(name)
                            || name.strip_prefix(b"__imp_").is_some_and(|name| inputs.import_slots.contains_key(name))
                    }
                };
                loaded.then(|| (oi as u32, bald_pe_incr_state::state::name_key(name)))
            })
        })
        .collect();
    kept.sort_unstable();
    kept
}
/// `State::local_imports`: under lld-link, the objects referring to an
/// `__imp_X` the link made a pointer to its own X for, and each such name
/// (object `u32::MAX`).
fn local_imports(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> Vec<(u128, u32)> {
    if inputs.prepared.gnu_ld {
        return Vec::new();
    }
    let names: FxHashSet<&[u8]> = (inputs.definitions.par_iter(par))
        .filter(|(name, def)| {
            name.starts_with(b"__imp_")
                && def.source().is_none()
                && (inputs.import_thunks.get::<[u8]>(name) != Some(&def.rva))
                && !(inputs.import_slots).contains_key(&name[6..])
        })
        .map(|(name, _)| name)
        .collect();
    if names.is_empty() {
        return Vec::new();
    }
    use bald_pe_incr_model::LocalImportOwner as Owner;
    let marks: &[Owner] = if inputs.ignore_local_imports { &[Owner::LOCAL, Owner::IGNORED] } else { &[Owner::LOCAL] };
    let mut out: Vec<(u128, u32)> = names.iter().flat_map(|n| marks.iter().map(|m| m.row(name_key(n)))).collect();
    for (oi, object) in inputs.objects.iter().enumerate() {
        out.extend(
            (object.symbols.iter())
                .filter(|s| s.section_number == 0 && s.storage_class == IMAGE_SYM_CLASS_EXTERNAL)
                .map(|s| object.symbol_name(s))
                .filter(|name| names.contains(name))
                .filter_map(|name| Owner::object(oi).map(|owner| owner.row(name_key(name)))),
        );
    }
    out.sort_unstable();
    out.dedup();
    out
}
/// `State::chain_names`: under lld-link, the alias sources another
/// `/ALTERNATENAME` names as its target and the names of the archive
/// members defining a target, and the objects mentioning them.
fn chain_names(inputs: &Inputs<'_, '_>) -> Vec<(u128, u32, u8)> {
    let key = bald_pe_incr_state::state::name_key;
    if inputs.prepared.gnu_ld {
        return Vec::new();
    }
    let Ok(aliases) = bald_coff::alternate_names(inputs.objects) else {
        return Vec::new();
    };
    let sources: FxHashSet<&[u8]> = aliases.iter().map(|&(from, _)| from).collect();
    let mut names: FxHashSet<&[u8]> = (aliases.iter()).map(|&(_, to)| to).filter(|to| sources.contains(to)).collect();
    if names.is_empty() {
        return Vec::new();
    }
    // Whether an applied pair loads its target's member, and so makes
    // lld-link repeat its pass, depends on the references to every name
    // that member defines.
    let targets: FxHashSet<&[u8]> = aliases.iter().map(|&(_, to)| to).collect();
    for object in inputs.objects {
        if object.origin.archive_name_len() == 0 {
            continue;
        }
        let defines = (object.symbols.iter())
            .filter(|s| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0)
            .map(|s| object.symbol_name(s));
        if defines.clone().any(|name| targets.contains(name)) {
            names.extend(defines);
        }
    }
    let mut chain: Vec<(u128, u32, u8)> = names.iter().map(|n| (key(n), u32::MAX, 0)).collect();
    for (oi, object) in inputs.objects.iter().enumerate() {
        chain.extend(chain_bits(object, &names).map(|(n, bits)| (key(n), oi as u32, bits)));
    }
    chain.sort_unstable();
    chain
}
/// The external symbols of `object` among `names`, with bit 1 for a
/// reference and bit 2 for a definition.
fn chain_bits<'o>(object: &'o CoffObject<'_>, names: &FxHashSet<&[u8]>) -> impl Iterator<Item = (&'o [u8], u8)> {
    let mut bits: FxHashMap<&'o [u8], u8> = FxHashMap::default();
    for symbol in &object.symbols {
        let name = object.symbol_name(symbol);
        if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && names.contains(name) {
            *bits.entry(name).or_default() |= if symbol.section_number > 0 { 2 } else { 1 };
        }
    }
    bits.into_iter()
}

/// Each object loaded on demand that exports names (`all` do, or by directive), what it
/// defines, and the other objects that refer to that but `weak`ly, which loads none.
fn exporters(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    refs: &[(u64, u32)],
    all: bool,
    weak: &[(u32, u128)],
) -> Vec<bald_pe_incr_state::state::Exporter> {
    let exports = |object: &CoffObject<'_>| {
        all || object.directive_values(bald_coff_directive_option::DirectiveOption::Export).next().is_some()
    };
    par.iter(inputs.objects)
        .enumerate()
        .filter(|(_, object)| ObjectOrigin::of(object).on_demand() && exports(object))
        .map(|(oi, object)| {
            let defined = |s: &&Symbol| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0;
            let (mut users, mut keys) = (Vec::new(), Vec::new());
            for name in object.symbols.iter().filter(defined).map(|s| object.symbol_name(s)) {
                let (hash, key) = (fx(name), name_key(name));
                let start = refs.partition_point(|r| r.0 < hash);
                users.extend(
                    (refs[start..].iter().take_while(|r| r.0 == hash).map(|r| r.1))
                        .filter(|&user| user != u32::MAX && user as usize != oi)
                        .filter(|&user| weak.binary_search(&(user, key)).is_err()),
                );
                keys.push(key);
            }
            users.sort_unstable();
            users.dedup();
            (oi as u32, keys, Some(users))
        })
        .collect()
}

/// Section names a merge sent to an output section of another name.
fn merges(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> Vec<(Vec<u8>, u32)> {
    let p = inputs.prepared;
    let merges: FxHashMap<&[u8], u32> = par
        .iter(inputs.objects)
        .zip(&p.placements)
        .fold(FxHashMap::default, |mut merges, (object, placements)| {
            for (si, placement) in placements.iter().enumerate() {
                if placement.dropped() {
                    continue;
                }
                let name = object.section_name_at(si);
                let base = bald_coff_types::subsection::Namespace::of(name).bytes();
                if p.outsecs[placement.out.index()].name != base {
                    merges.entry(base).or_insert(placement.out.index() as u32);
                }
            }
            merges
        })
        .reduce(FxHashMap::default, |mut a, b| {
            for (name, out) in b {
                a.entry(name).or_insert(out);
            }
            a
        });
    let mut merges = merges;
    for (&name, &out) in &p.out_index {
        // Keep aliases even when their original input had no contribution:
        // an edit may materialize the empty .bss/.xdata for the first time.
        let mut out = out;
        while let Some(merged) = p.merged.get(out.index()).copied().flatten() {
            out = merged.target;
        }
        if p.outsecs[out.index()].name != name {
            merges.entry(name).or_insert(out.index() as u32);
        }
    }
    let mut merges: Vec<(Vec<u8>, u32)> = merges.into_iter().map(|(n, o)| (n.to_vec(), o)).collect();
    merges.sort_unstable();
    merges
}

/// Where each suffix of a `$` namespace lies (`State::suffix_runs`), but for
/// the sections a reflow keeps in order.
fn suffix_runs(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    registries: &[Vec<u8>],
) -> bald_pe_incr_suffix_order::Runs {
    use bald_pe_incr_suffix_order::Recorder;
    let p = inputs.prepared;
    (par.iter(inputs.objects).zip(&p.placements).enumerate())
        .fold(Recorder::default, |mut recorder, (oi, (object, placements))| {
            for (si, placement) in placements.iter().enumerate() {
                let name = object.section_name_at(si);
                if placement.dropped() || placement.folded || !name.contains(&b'$') {
                    continue;
                }
                if bald_pe_incr_ordered_state::tracked_group(name, registries).is_none() {
                    let header = &object.sections[si];
                    let (out, len) = (placement.out.index() as u32, u64::from(header.size_of_raw_data));
                    recorder.note(oi as u32, out, name, header.characteristics, placement.off, len);
                }
            }
            recorder
        })
        .reduce(Recorder::default, Recorder::merge)
        .runs()
}

/// Two data contributions need ordering even if their suffixes are equal.
/// Private code keeps its own slot in suffix order instead of entering a
/// table reflow that cannot account for its lack of public definitions.
#[derive(Default)]
struct Registries<'a>(FxHashMap<&'a [u8], bool>);

impl<'a> Registries<'a> {
    #[inline]
    fn join(&mut self, group: &'a [u8], repeated: bool) {
        self.0.entry(group).and_modify(|many| *many = true).or_insert(repeated);
    }

    #[inline(always)]
    fn note(&mut self, object: &'a CoffObject<'_>, placements: &bald_pe_placements::Placements) {
        for (si, placement) in placements.iter().enumerate() {
            let data = !placement.dropped() && object.sections[si].characteristics & IMAGE_SCN_CNT_CODE == 0;
            // A reflow of the exception table, which is sorted, would clear the records earlier patches added.
            let name = Some(object.section_name_at(si)).filter(|name| data && !exception_records(name));
            if let Some(group) = name.and_then(bald_pe_incr_refs::policy::group_of) {
                self.join(group, false);
            }
        }
    }

    #[inline]
    fn merge(mut self, other: Self) -> Self {
        for (group, joined) in other.0 {
            self.join(group, joined);
        }
        self
    }

    #[inline]
    fn repeated(self) -> Vec<Vec<u8>> {
        self.0.into_iter().filter(|(_, joined)| *joined).map(|(group, _)| group.to_vec()).collect()
    }
}

/// Data groups with multiple placed contributions (`State::groups`).
fn groups(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> Vec<Vec<u8>> {
    let mut groups = par
        .iter(inputs.objects)
        .zip(&inputs.prepared.placements)
        .fold(Registries::default, |mut seen, (object, placements)| {
            seen.note(object, placements);
            seen
        })
        .reduce(Registries::default, Registries::merge)
        .repeated();
    groups.sort_unstable();
    groups
}

/// `.pdata` sections: a patch sorts the image's exception table again, so
/// their records have no place an object keeps, and freeing one by its old
/// offset would wipe other objects' records.
fn exception_records(name: &[u8]) -> bool {
    bald_coff_types::section_family::is_pdata(name)
}

fn detail(par: &bald_par::Par, inputs: &Inputs<'_, '_>, oi: usize, object: &CoffObject<'_>) -> ObjectDetail {
    let p = inputs.prepared;
    let mut keys = bald_pe_incr_model::keys::section_keys(par, object, &p.comdats[oi]);
    let mut sections = Vec::new();
    for (si, placement) in p.placements[oi].iter().enumerate() {
        if placement.dropped() || placement.folded || exception_records(object.section_name_at(si)) {
            continue;
        }
        let header = &object.sections[si];
        sections.push(SectionState {
            key: std::mem::take(&mut keys[si]),
            out: u32::try_from(placement.out.index()).unwrap_or(u32::MAX),
            off: placement.off,
            len: u64::from(header.size_of_raw_data),
            capacity: bald_pe_write_plan::incremental_slot(object, si),
        });
    }
    // External definitions this object is the source of, with the room a
    // jump would have at each: up to the next external in its section, or
    // the end of the section's slot. Data has none.
    let locals = inputs.local_rvas.object(oi, object, &inputs.prepared.placements[oi]);
    let local = |index: usize| locals.and_then(|locals| locals.get(index)).unwrap_or(NO_RVA);
    let definition = inputs.definitions.of_object(object);
    let mut externals: Vec<(usize, u64, usize)> = Vec::new();
    for (i, symbol) in object.symbols.iter().enumerate() {
        if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
            continue;
        }
        let name = object.symbol_name(symbol);
        if !definition(i, name).is_some_and(|d| d.is_source(oi, i)) || local(i) == NO_RVA {
            continue;
        }
        externals.push((symbol.section_number as usize - 1, local(i), i));
    }
    externals.sort_unstable_by_key(|e| (e.0, e.1));
    let pinned = externals
        .iter()
        .enumerate()
        .map(|(at, &(si, rva, i))| {
            let placement = p.placements[oi][si];
            let out = &p.outsecs[placement.out.index()];
            let code = object.sections[si].characteristics & IMAGE_SCN_CNT_CODE != 0;
            let slot_end = out.rva + placement.off + bald_pe_write_plan::incremental_slot(object, si);
            let next = externals.get(at + 1).filter(|next| next.0 == si).map_or(slot_end, |next| next.1);
            Pinned {
                key: name_key(object.symbol_name(&object.symbols[i])),
                rva,
                thunk_room: if code { next.min(slot_end).saturating_sub(rva) } else { 0 },
            }
        })
        .collect();
    ObjectDetail {
        sections,
        pinned,
        pdb_state: inputs.pdb_states.get(oi).map(|state| pdb_state(state)).unwrap_or_default(),
    }
}

/// A re-placing patch only compares a module's type records: keep their
/// digest.
fn pdb_state(state: &[u8]) -> Vec<u8> {
    bald_cache_codec::Cursor::new(state)
        .blob()
        .and_then(|raw| {
            let digest = bald_pdb_incremental_edits::edits::type_digest(raw);
            bald_pdb_incremental_state::state::advance_state(state, &digest)
        })
        .unwrap_or_default()
}

/// Give the objects recorded in detail their PDB modules' states, for a
/// state recorded alongside the PDB (with no `pdb_states`).
pub fn add_pdb_states(state: &mut State, pdb_states: &[Vec<u8>]) {
    for (object, pdb) in state.objects.iter_mut().zip(pdb_states) {
        if let Some(detail) = &mut object.detail {
            detail.pdb_state = pdb_state(pdb);
        }
    }
}

/// The name keys of the definitions in executable sections that are not an
/// input's COFF function (`Guard::untyped`).
fn untyped(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> Vec<u128> {
    let mut keys: Vec<u128> = (inputs.definitions.par_iter(par))
        .filter(|(_, def)| {
            inputs.prepared.outsecs[def.out.index()].chars & IMAGE_SCN_MEM_EXECUTE != 0
                && !def.source().is_some_and(|(object, symbol)| {
                    (inputs.objects.get(object))
                        .and_then(|object| object.symbols.get(symbol))
                        .is_some_and(|symbol| symbol.sym_type & 0x30 == 0x20)
                })
        })
        .map(|(name, _)| name_key(name))
        .collect();
    keys.sort_unstable();
    keys.dedup();
    keys
}

/// The COMDATs some copy of which selects by size or contents, even one a larger
/// displaced: an ANY copy then merges into that selection (`bald_pe_comdat`).
fn content_comdats(par: &bald_par::Par, comdats: &[Vec<Option<bald_pe_comdat::Comdat<'_>>>]) -> Vec<u128> {
    use bald_pe_comdat::Comdat;
    let mut keys: Vec<u128> = par
        .iter(comdats)
        .flat_map_iter(|roles| {
            roles.iter().filter_map(|role| match role {
                Some(Comdat::Leader { key, selection }) if selection.content_sensitive() => Some(name_key(key)),
                Some(Comdat::LocalOnly { key }) => Some(name_key(key)),
                _ => None,
            })
        })
        .collect();
    par.sort_unstable(&mut keys);
    keys.dedup();
    keys
}
