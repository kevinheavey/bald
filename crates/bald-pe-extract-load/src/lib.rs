mod equal;
use anyhow::{Context, Result};
use bald_coff as coff;
use bald_coff_archive as coff_archive;
use bald_input_storage::par_collect_ok;
use bald_par::ParIteratorExt as _;
use bald_pe_extract_types::direct_object_key;
use rayon::prelude::*;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use bald_pe_driver_lto::lto;
use bald_pe_extract_types::{CachedArchive, ExtractionCache, MemberRewrite, ParsedCoff};
pub enum Prepared<'a> {
    Complete(Vec<ParsedCoff<'a>>, Vec<coff_archive::ShortImport>),
    Eager(Vec<ParsedCoff<'a>>),
}
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the extraction inputs")]
pub fn prepare<'a>(
    par: &bald_par::Par,
    paths: &[std::path::PathBuf],
    datas: &[&'a [u8]],
    entry: &str,
    lazy: &[bool],
    cache: &mut ExtractionCache<'a>,
    lto: &mut lto::Lto<'_, 'a>,
    phase: &mut dyn FnMut(&str),
) -> Result<Prepared<'a>> {
    let ExtractionCache {
        names,
        indexed_inputs,
        object_slots,
        bitcode_slots,
        definers: ar_index,
        definer_ranks,
        archives,
        objects: cached_objects,
        missing_definers,
        pending_export_mangles,
        completed,
        rewrite_member,
        same_bytes,
        provider_entries,
        deferred_libraries,
        arm64ec,
        archive_origins,
        types_ahead,
        loaded,
        ..
    } = cache;
    anyhow::ensure!(paths.len() == datas.len(), "PE extraction needs one path per input");
    anyhow::ensure!(*indexed_inputs <= datas.len(), "PE extraction lost previously indexed inputs");
    // Every existing definer stays first in the append-only archive index.
    // Only a previously failed lookup can change the old traversal. Include
    // misses later satisfied by another member, not just final undefineds:
    // a new provider for an early miss can change which later member is pulled.
    let mut unchanged = !ar_index.is_empty() && !*pending_export_mangles;
    // Archive symbol index: name → (data index, member header offset). First
    // definer wins. Member vectors remain in file order, so selected offsets
    // can be found without building another hash table for every member.
    // Appended default libraries cannot replace any earlier archive's first
    // definer. Extend this immutable index once; restart only reachability.
    // GNU-style MinGW links repeat libraries (-lkernel32 three times; the
    // ld.lld driver drops repeats). A repeat holds the same bytes and its
    // index adds no first definer: parse and intern each archive once, and
    // give a repeat the first's members and name IDs.
    let mut first_of = rustc_hash::FxHashMap::default();
    let is_archive: Vec<bool> =
        par.iter(&datas[*indexed_inputs..]).map(|data| coff_archive::is_archive(data)).collect();
    let candidates: Vec<Option<usize>> = (*indexed_inputs..datas.len())
        .zip(&is_archive)
        .map(|(i, &archive)| {
            let first = archive.then(|| *first_of.entry((&paths[i], datas[i].len())).or_insert(i));
            first.filter(|&first| first != i)
        })
        .collect();
    let (indexed, repeats): (Vec<_>, Vec<_>) = par
        .iter(&datas[*indexed_inputs..])
        .zip(&candidates)
        .map_par(|par, (&data, &candidate)| {
            if !coff_archive::is_archive(data) {
                return (None, None);
            }
            // A repeated path is usually mapped once: the same bytes, without
            // comparing megabytes of them.
            match candidate.filter(|&first| std::ptr::eq(datas[first], data) || datas[first] == data) {
                Some(first) => (None, Some(first)),
                None => {
                    let loaded = rewrite_member.is_none().then(|| loaded.archive(data)).flatten();
                    let index = |par| {
                        let archive = index_archive(par, data, *rewrite_member)?;
                        let hashed = archive.0.iter().map(|(name, _)| Hashed::new(name)).collect();
                        anyhow::Ok((archive, hashed))
                    };
                    (Some(loaded.map_or_else(|| index(par), Ok)), None)
                }
            }
        })
        .unzip();
    // A repeat shares its first occurrence's index, not a copy of it.
    let mut parsed: Vec<(usize, Shared<'a>, bool)> = Vec::new();
    // What the names of each index that is no repeat are read for.
    let mut hashes = Vec::new();
    // Each parsed archive's position in `parsed`, and the repeat's source.
    let mut parsed_at = rustc_hash::FxHashMap::default();
    let mut repeat_of = Vec::new();
    for (offset, archive) in indexed.into_iter().enumerate() {
        let i = *indexed_inputs + offset;
        let d = datas[i];
        if let Some(first) = repeats[offset] {
            let at = parsed_at[&first];
            parsed_at.insert(i, parsed.len());
            repeat_of.push(Some(at));
            parsed.push((i, parsed[at].1.clone(), false));
        } else if let Some(archive) = archive {
            parsed_at.insert(i, parsed.len());
            repeat_of.push(None);
            let ((index, sorted, members), hashed): (_, Vec<Hashed>) =
                archive.with_context(|| format!("{}: cannot read archive", paths[i].display()))?;
            hashes.push(hashed);
            parsed.push((i, (Arc::new(index), sorted, members), false));
        } else if lazy.get(i).copied().unwrap_or(false) && (coff::is_coff(d) || bald_llvm_lto::is_bitcode(d)) {
            // A `/START-LIB` object: an archive of one member, indexed by its
            // external definitions, as lld-link indexes lazy objects.
            let name = bald_input_name::stable_input_name(&bald_input_file_name::of_path(&paths[i])).into_owned();
            let object = if coff::is_coff(d) {
                Arc::new(coff::CoffObject::parse(name, d).map_err(bald_error_core::Error::into_anyhow)?)
            } else {
                lto.parse(par, name, d)?
            };
            let index: coff_archive::SymbolIndex<'a> = (object.symbols.iter().enumerate())
                .filter(|(_, symbol)| {
                    symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                        && (symbol.section_number != 0 || symbol.value != 0)
                })
                .map(|(at, _)| {
                    let at = bald_coff_types::SymbolId::from_u32(at as u32);
                    (object.symbol_name_at(at), 0)
                })
                .collect();
            hashes.push(index.iter().map(|(name, _)| Hashed::new(name)).collect());
            cached_objects.insert(bald_pe_extract_types::MemberKey::start_lib(i).object_key(), object.clone());
            repeat_of.push(None);
            let members = coff_archive::Members::walked(
                vec![(0, coff_archive::Member::Coff(d))],
                vec![std::borrow::Cow::Borrowed("")],
            );
            parsed.push((i, (Arc::new(index), coff_archive::Traversal::MemberOrder, members), true));
        } else if coff::is_coff(d) {
            object_slots.push(i);
        } else if bald_llvm_lto::is_bitcode(d) {
            object_slots.push(i);
            bitcode_slots.push(i);
        } else {
            let error = anyhow::anyhow!("{} is neither a supported COFF object nor an archive", paths[i].display());
            return Err(if coff_archive::is_msvc_gl(d) { error.context(coff::MsvcGl) } else { error });
        }
    }
    // Collected in parallel: Debug Clang's archives index two million names.
    let first_indexes: Vec<_> = (parsed.iter().zip(&repeat_of))
        .filter(|(_, repeat)| repeat.is_none())
        .map(|((_, (index, ..), _), _)| index)
        .collect();
    let batch = (par.iter(&first_indexes).zip(hashes))
        .map(|(index, hashed)| (index.iter().map(|&(name, _)| std::borrow::Cow::Borrowed(name)).collect(), hashed))
        .collect();
    let ids = names.intern_lists(par, batch);
    let starts: Vec<usize> = std::iter::once(0)
        .chain(first_indexes.iter().scan(0, |end, index| {
            *end += index.len();
            Some(*end)
        }))
        .collect();
    let split: Vec<Arc<Vec<usize>>> = par.windows(&starts, 2).map(|at| Arc::new(ids[at[0]..at[1]].to_vec())).collect();
    let mut split = split.into_iter();
    // In a first round that keeps only first providers, each is the first
    // place its name has in the archives: found in parallel.
    let fresh = ar_index.is_empty() && !*arm64ec && !lto.gnu_ld();
    let mut providers = FirstProviders::new(par, ar_index, definer_ranks, names.symbol_count())?;
    if fresh {
        let slots: Vec<usize> =
            (parsed.iter().zip(&repeat_of)).filter(|(_, repeat)| repeat.is_none()).map(|((i, ..), _)| *i).collect();
        // As below, a library that was loaded whole offers nothing.
        let mut loaded: Vec<bool> = slots.iter().map(|&i| archive_origins.contains_key(&paths[i])).collect();
        if !loaded.contains(&true) {
            loaded.clear();
        }
        let member = |archive: usize, rank: usize| (slots[archive], first_indexes[archive][rank].1);
        providers.fill(par, &ids, &starts, &loaded, &member);
    }
    let mut ids_of: Vec<Arc<Vec<usize>>> = Vec::with_capacity(parsed.len());
    for repeat in &repeat_of {
        let index_ids = match repeat {
            Some(at) => ids_of[*at].clone(),
            None => split.next().expect("each index that is no repeat has its IDs"),
        };
        ids_of.push(index_ids);
    }
    let bald_pe_extract_types::ProviderEntries { entries, last: last_entry, again, repeats: provider_repeats } =
        provider_entries;
    last_entry.resize(providers.members.len(), usize::MAX);
    let firsts: Vec<usize> = parsed.iter().map(|&(i, ..)| i).collect();
    for (((i, (index, sorted_index, members), lazy_object), index_ids), repeat) in
        parsed.into_iter().zip(ids_of).zip(&repeat_of)
    {
        // `--whole-archive` has loaded every member. GNU ld goes on to look
        // for what a weak definition of one leaves open, but in later files.
        // And lld-link for what `/discard-section` took from one.
        let loaded = archive_origins.contains_key(&paths[i]);
        let offered = if loaded || fresh { 0 } else { index.len() };
        // A repeat provides what its first occurrence does: GNU candidates
        // derive its entries, so record only that it repeats.
        if let Some(at) = repeat
            && !loaded
        {
            provider_repeats.entry(firsts[*at]).or_default().push(i);
        }
        for (rank, (&(name, off), &id)) in index[..offered].iter().zip(index_ids.iter()).enumerate() {
            if *arm64ec && pair_offered_elsewhere(name, i, names, providers.members) {
                continue;
            }
            if providers.insert(id, (i, off), rank) {
                unchanged = unchanged && !missing_definers.contains(&id);
            } else if lto.gnu_ld() {
                // A later provider can replace a GNU backward-reference fallback.
                unchanged = false;
                if repeat.is_none() {
                    if providers.members[id].is_some_and(|first| first.0 == i) || last_entry[id] == i {
                        again.push((i, id, off));
                    } else {
                        last_entry[id] = i;
                        entries.push((id, (i, off)));
                    }
                }
            } else if !deferred_libraries.contains(&i)
                && providers.members[id].is_some_and(|first| deferred_libraries.contains(&first.0))
            {
                // lld-link reads this library before the command line's
                // `/DEFAULTLIB`s, so it defines the name first.
                unchanged = false;
            }
        }
        archives.insert(i, CachedArchive { members, lazy_object, index, index_ids, sorted_index });
    }
    *indexed_inputs = datas.len();
    phase("pe-archive-index");

    if let Some(previous) = completed.take()
        && unchanged
        && previous.entry == entry
        && previous.eager_count == object_slots.len()
    {
        phase("pe-archive-reuse");
        return Ok(Prepared::Complete(previous.objects, previous.imports));
    }
    missing_definers.clear();

    // libLTO's global context is serial; keep native COFF parsing parallel.
    for &i in bitcode_slots.iter() {
        if let std::collections::hash_map::Entry::Vacant(slot) = cached_objects.entry(direct_object_key(i)) {
            slot.insert(lto.parse(par, bald_input_file_name::of_path(&paths[i]).into_owned(), datas[i])?);
        }
    }
    if !same_bytes.is_empty() {
        equal::reuse(paths, datas, object_slots, same_bytes, cached_objects)?;
    }
    // Indexed parallel collection preserves command-line order, which keeps
    // first-definition and section-layout semantics deterministic.
    let mut objects: Vec<ParsedCoff> = par_collect_ok(
        par,
        par.iter(object_slots).map(|&i| {
            if let Some(object) = cached_objects.get(&direct_object_key(i)) {
                return Ok(object.clone());
            }
            // rustc's per-link symbols object keeps one name (and PDB module).
            let name = bald_input_file_name::of_path(&paths[i]).into_owned();
            let name = bald_input_name::stable_input_name(&name).into_owned();
            loaded
                .object(name, datas[i])
                .map(|mut object| {
                    if let (Some(ahead), Ok(types)) = (types_ahead.as_deref(), object.codeview_types()) {
                        ahead.offer(types);
                    }
                    object.origin = object
                        .origin
                        .with_rank(i as u32)
                        .with_archive_name_len(cache.archive_origins.get(&paths[i]).copied().unwrap_or(0));
                    Arc::new(object)
                })
                .map_err(bald_error_core::Error::into_anyhow)
        }),
    )?;
    if let Some(aliases) = lto.wrapped_aliases() {
        for (&slot, object) in object_slots.iter().zip(&mut objects) {
            if aliases.restore(object) {
                cached_objects.insert(direct_object_key(slot), object.clone());
            }
        }
    }
    let gnu = lto.gnu_ld();
    for (&slot, object) in object_slots.iter().zip(&mut objects) {
        if lto.has_ir() {
            // Byte-equal input reuse clones parsed metadata. Recompute the
            // slot's provenance so a native copy cannot inherit an LTO flag.
            let generated = lto.is_generated(datas[slot]);
            if object.lto_generated != generated {
                Arc::make_mut(object).lto_generated = generated;
            }
        }
        let length = cache.archive_origins.get(&paths[slot]).copied().unwrap_or(0);
        if object.origin.archive_name_len() != length || object.origin.rank() != slot as u32 {
            Arc::make_mut(object).origin = object.origin.with_archive_name_len(length).with_rank(slot as u32);
        }
        if gnu && object.has_non_gnu_directives() {
            Arc::make_mut(object).retain_gnu_directives();
        }
        cached_objects.entry(direct_object_key(slot)).or_insert_with(|| object.clone());
    }
    phase("pe-coff-objects");
    // Pure object links have no lazy members to discover. Avoid walking and
    // copying every object's symbol names twice to construct archive liveness
    // sets that cannot select anything.
    if ar_index.is_empty() {
        return Ok(Prepared::Complete(objects, cache.eager_imports.clone()));
    }
    Ok(Prepared::Eager(objects))
}

/// Whether an ARM64EC link's library at `slot` does not offer function
/// `name`, as lld-link's `checkLazyECPair`: a library read earlier offers
/// its other spelling (`#f` for `f`, `f` for `#f`), so one function never
/// comes from two libraries depending on how it is referenced.
#[cold]
fn pair_offered_elsewhere(
    name: &[u8],
    slot: usize,
    names: &bald_pe_archive_names::ArchiveNames<'_>,
    providers: &[Option<(usize, u64)>],
) -> bool {
    if name.starts_with(b"__imp_") {
        return false;
    }
    let Some(pair) = bald_pe_arm64ec_names::pair(name) else { return false };
    names.lookup(&pair).and_then(|id| providers.get(id).copied().flatten()).is_some_and(|(other, _)| other != slot)
}

/// An archive's symbol index, whether a sorted second linker member follows,
/// and its members.
use bald_pe_archive_names::Hashed;
use bald_pe_extract_types::loaded::Indexed;
/// [`Indexed`], its index shared with the library's repeats.
type Shared<'a> = (Arc<coff_archive::SymbolIndex<'a>>, coff_archive::Traversal, coff_archive::Members<'a>);

/// `data`'s symbol index, with members read as extraction pulls them in, as
/// lld reads an archive. Rewritten members (`MemberRewrite`) are walked and
/// rewritten here, once each.
fn index_archive<'a>(par: &bald_par::Par, data: &'a [u8], rewrite: Option<&MemberRewrite<'a>>) -> Result<Indexed<'a>> {
    let Some(rewrite) = rewrite else {
        return coff_archive::Archive::parse_index(par, data);
    };
    let mut archive = coff_archive::Archive::parse(par, data)?;
    for (_, member) in &mut archive.members {
        if let coff_archive::Member::Coff(bytes) = member
            && let Some(renamed) = rewrite(bytes)
        {
            *bytes = renamed;
        }
    }
    Ok((archive.index, archive.sorted_index, coff_archive::Members::walked(archive.members, archive.names)))
}

/// The first provider and its rank are installed together. Keep split storage
/// so ordinary lookups never read the ranks used only by selection replay.
struct FirstProviders<'a> {
    members: &'a mut [Option<(usize, u64)>],
    ranks: &'a mut [u32],
}

impl<'a> FirstProviders<'a> {
    fn new(
        par: &bald_par::Par,
        members: &'a mut Vec<Option<(usize, u64)>>,
        ranks: &'a mut Vec<u32>,
        count: usize,
    ) -> Result<Self> {
        anyhow::ensure!(members.len() == ranks.len(), "PE archive provider ranks are inconsistent");
        bald_parallel_write::grow_to(par, members, count, None);
        bald_parallel_write::grow_to(par, ranks, members.len(), 0);
        Ok(Self { members, ranks })
    }
    /// The first place of each ID in `ids`, the concatenated indexes of
    /// archives that start at `starts`, where nothing has a provider yet.
    /// `loaded` tells which archives offer nothing, or is empty if all do.
    fn fill(
        &mut self,
        par: &bald_par::Par,
        ids: &[usize],
        starts: &[usize],
        loaded: &[bool],
        member: &(dyn Fn(usize, usize) -> (usize, u64) + Sync),
    ) {
        let first: Vec<AtomicUsize> =
            par.into_iter(0..self.members.len()).map(|_| AtomicUsize::new(usize::MAX)).collect();
        let archive_of = |at: usize| starts.partition_point(|&start| start <= at) - 1;
        par.iter(ids).enumerate().for_each(|(at, &id)| {
            if loaded.is_empty() || !loaded[archive_of(at)] {
                first[id].fetch_min(at, Relaxed);
            }
        });
        (par.iter_mut(&mut *self.members).zip(&mut *self.ranks).zip(first)).for_each(
            |((slot, provider_rank), first)| {
                let at = first.into_inner();
                if at != usize::MAX {
                    let archive = archive_of(at);
                    let rank = at - starts[archive];
                    *slot = Some(member(archive, rank));
                    *provider_rank = u32::try_from(rank).unwrap_or(u32::MAX);
                }
            },
        );
    }
    fn insert(&mut self, id: usize, member: (usize, u64), rank: usize) -> bool {
        if self.members[id].is_some() {
            return false;
        }
        self.members[id] = Some(member);
        self.ranks[id] = u32::try_from(rank).unwrap_or(u32::MAX);
        true
    }
}

#[test]
fn first_provider_keeps_its_rank_across_restarts() {
    bald_test_support_par::par(|par| {
        let (mut members, mut ranks) = (Vec::new(), Vec::new());
        let mut first = FirstProviders::new(par, &mut members, &mut ranks, 2).unwrap();
        assert!(first.insert(1, (0, 8), 0));
        let mut next = FirstProviders::new(par, &mut members, &mut ranks, 3).unwrap();
        assert!(!next.insert(1, (3, 16), 4));
        assert!(next.insert(2, (3, 32), usize::MAX));
        assert_eq!(members, [None, Some((0, 8)), Some((3, 32))]);
        assert_eq!(ranks, [0, 0, u32::MAX]);
        ranks.pop();
        assert!(FirstProviders::new(par, &mut members, &mut ranks, 3).is_err());
    });
}

#[test]
fn parallel_providers_are_those_of_serial_insertion() {
    bald_test_support_par::par(|par| {
        // Empty archives, names within one twice and names in several.
        let indexes: [&[usize]; 5] = [&[], &[3, 1, 3], &[], &[1, 4, 0], &[5, 4, 3]];
        let member = |archive: usize, rank: usize| (archive * 10, (archive * 100 + rank) as u64);
        for loaded in [vec![], vec![false, true, false, false, true]] {
            let (mut members, mut ranks) = (Vec::new(), Vec::new());
            let mut serial = FirstProviders::new(par, &mut members, &mut ranks, 7).unwrap();
            for (archive, ids) in indexes.iter().enumerate() {
                if loaded.get(archive) == Some(&true) {
                    continue;
                }
                for (rank, &id) in ids.iter().enumerate() {
                    serial.insert(id, member(archive, rank), rank);
                }
            }
            let ids = indexes.concat();
            let (mut filled, mut filled_ranks) = (Vec::new(), Vec::new());
            let mut parallel = FirstProviders::new(par, &mut filled, &mut filled_ranks, 7).unwrap();
            parallel.fill(par, &ids, &[0, 0, 3, 3, 6, 9], &loaded, &member);
            assert_eq!((filled, filled_ranks), (members, ranks));
        }
    });
}
