use anyhow::{Context, Result, ensure};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bstr::ByteSlice;
use rayon::iter::{
    IndexedParallelIterator as _, IntoParallelIterator as _, IntoParallelRefIterator as _,
    IntoParallelRefMutIterator as _, ParallelIterator as _,
};
use rayon::slice::ParallelSlice as _;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::hash_map::Entry;
use std::sync::atomic::{AtomicBool, Ordering};

use super::IcfOptions;

/// Definitions are merged in this many shards, by name hash, in parallel.
const SHARDS: usize = 64;
/// A definition's (object, section).
type At = (usize, usize);

/// Each section's external names, flat: section `si`'s are
/// `names[starts[si]..starts[si + 1]]` (one vector per section
/// costs millions of allocations).
#[derive(Default)]
struct SectionNames<'a> {
    starts: Vec<u32>,
    names: Vec<&'a [u8]>,
}

impl<'a> SectionNames<'a> {
    fn new(sections: usize, mut pairs: Vec<(u32, &'a [u8])>) -> Self {
        pairs.sort_by_key(|&(section, _)| section);
        let mut starts = vec![0; sections + 1];
        for &(section, _) in &pairs {
            starts[section as usize + 1] += 1;
        }
        for index in 0..sections {
            starts[index + 1] += starts[index];
        }
        Self { starts, names: pairs.into_iter().map(|(_, name)| name).collect() }
    }

    fn of(&self, section: usize) -> &[&'a [u8]] {
        &self.names[self.starts[section] as usize..self.starts[section + 1] as usize]
    }
}

/// One shard's definitions: each name's first, and any further ones.
#[derive(Default)]
struct Definitions<'a> {
    first: FxHashMap<&'a [u8], At>,
    more: FxHashMap<&'a [u8], Vec<At>>,
}

fn shard(name: &[u8]) -> usize {
    use std::hash::{Hash, Hasher};
    let mut hasher = rustc_hash::FxHasher::default();
    name.hash(&mut hasher);
    (hasher.finish() >> 58) as usize
}

/// A run of objects' names, sharded by name hash. Objects are scanned in
/// runs: one set of shard vectors per object costs millions of allocations.
struct Names<'a> {
    significant: [Vec<&'a [u8]>; SHARDS],
    definitions: [Vec<(&'a [u8], At)>; SHARDS],
    aliases: [Vec<(&'a [u8], &'a [u8])>; SHARDS],
}

impl Default for Names<'_> {
    fn default() -> Self {
        Self {
            significant: std::array::from_fn(|_| Vec::new()),
            definitions: std::array::from_fn(|_| Vec::new()),
            aliases: std::array::from_fn(|_| Vec::new()),
        }
    }
}

/// One object's sections' marks and names.
struct Scan<'a> {
    unique: Vec<AtomicBool>,
    section_names: SectionNames<'a>,
}

/// One object's share of [`keep_unique`].
fn scan<'a>(oi: usize, object: &'a CoffObject<'a>, options: IcfOptions<'_>, names: &mut Names<'a>) -> Result<Scan<'a>> {
    ensure!(
        object.symbols.iter().all(|symbol| symbol.section_number as i64 <= object.sections.len() as i64),
        "{}: COFF symbol names a missing section during safe ICF",
        object.name
    );
    let mut out = Scan {
        unique: (0..object.sections.len()).map(|_| AtomicBool::new(false)).collect(),
        section_names: SectionNames::default(),
    };
    let mut section_names = Vec::new();
    let mut mark = |out: &mut Scan<'a>, index: usize| {
        let symbol = &object.symbols[index];
        if symbol.section_number > 0 {
            *out.unique[symbol.section_number as usize - 1].get_mut() = true;
        }
        if matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL) {
            let name = object.symbol_name(symbol);
            names.significant[shard(name)].push(name);
        }
    };
    let mut has_table = false;
    for (si, section) in object.sections.iter().enumerate() {
        if object.section_name_at(si) != b".llvm_addrsig" {
            continue;
        }
        has_table = true;
        let data = object.section_data(section);
        let mut position = 0;
        while position < data.len() {
            let index = bald_binary_read::leb128::read_uleb128(data, &mut position)
                .map_err(|error| anyhow::anyhow!("{}: invalid .llvm_addrsig: {error:?}", object.name))?;
            ensure!(
                index < object.symbols.len() as u64,
                "{}: invalid symbol index {index} in .llvm_addrsig",
                object.name
            );
            mark(&mut out, index as usize);
        }
    }
    if !has_table {
        // Without compiler evidence, references in this object can observe
        // addresses of definitions in any other object as well as its own.
        for index in 0..object.symbols.len() {
            mark(&mut out, index);
        }
    }
    for (index, symbol) in object.symbols.iter().enumerate() {
        let name = object.symbol_name(symbol);
        if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0 {
            let si = symbol.section_number as usize - 1;
            names.definitions[shard(name)].push((name, (oi, si)));
            section_names.push((si as u32, name));
            if (options.export_all && options.filter.allows(&object.name, name)) || *out.unique[si].get_mut() {
                names.significant[shard(name)].push(name);
            }
        }
        if let Some(fallback) = object.weak_fallback_index(bald_coff_types::SymbolId::from_usize_unchecked(index)) {
            let fallback = object.symbols.get(fallback.index()).context("COFF weak alias names a missing symbol")?;
            let target = object.symbol_name(fallback);
            names.aliases[shard(name)].push((name, target));
            if fallback.section_number > 0 && fallback.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
                names.definitions[shard(target)].push((target, (oi, fallback.section_number as usize - 1)));
            }
        }
    }
    out.section_names = SectionNames::new(object.sections.len(), section_names);
    Ok(out)
}

/// One shard of the names: where each is defined, which are significant,
/// and the fallback names each one's references may reach.
#[derive(Default)]
struct Shard<'a> {
    definitions: Definitions<'a>,
    significant: FxHashSet<&'a [u8]>,
    aliases: FxHashMap<&'a [u8], Vec<&'a [u8]>>,
}

fn keep_unique(objects: &[CoffObject<'_>], options: IcfOptions<'_>) -> Result<Vec<Vec<bool>>> {
    // Each object's marks, significant names, definitions and aliases are
    // its own: scan them in parallel. The fixed point below does not depend
    // on the order names are merged or visited in.
    let run = objects.len().div_ceil(8 * rayon::current_num_threads()).max(1);
    let (alternates, scans) = rayon::join(
        || bald_coff::alternate_names(objects),
        || {
            (objects.par_chunks(run).enumerate())
                .map(|(index, run_objects)| {
                    let mut names = Names::default();
                    let scans = (run_objects.iter().enumerate())
                        .map(|(at, object)| scan(index * run + at, object, options, &mut names))
                        .collect::<Result<Vec<_>>>()?;
                    Ok((names, scans))
                })
                .collect::<Result<Vec<_>>>()
        },
    );
    let (alternates, runs) = (alternates?, scans?);
    let (names, scans): (Vec<Names<'_>>, Vec<Vec<Scan<'_>>>) = runs.into_iter().unzip();
    // Merging into one map serially is expensive; each shard is merged on
    // its own.
    let mut shards: Vec<Shard<'_>> = (0..SHARDS)
        .into_par_iter()
        .map(|index| {
            // Sized up front: growing shards rehashed millions of names.
            let count = names.iter().map(|names| names.definitions[index].len()).sum();
            let mut definitions = Definitions {
                first: FxHashMap::with_capacity_and_hasher(count, Default::default()),
                more: FxHashMap::default(),
            };
            for names in &names {
                for &(name, at) in &names.definitions[index] {
                    match definitions.first.entry(name) {
                        Entry::Occupied(first) => {
                            definitions.more.entry(name).or_insert_with(|| vec![*first.get()]).push(at)
                        }
                        Entry::Vacant(first) => {
                            first.insert(at);
                        }
                    }
                }
            }
            // Objects without an address-significance table make every one
            // of their names significant.
            let count = names.iter().map(|names| names.significant[index].len()).sum();
            let mut significant = FxHashSet::with_capacity_and_hasher(count, Default::default());
            significant.extend(names.iter().flat_map(|names| names.significant[index].iter().copied()));
            let mut aliases: FxHashMap<_, Vec<_>> = FxHashMap::default();
            let own = alternates.iter().copied().filter(|&(from, _)| shard(from) == index);
            for (from, to) in own.chain(names.iter().flat_map(|names| names.aliases[index].iter().copied())) {
                aliases.entry(from).or_default().push(to);
            }
            Shard { definitions, significant, aliases }
        })
        .collect();
    names.into_par_iter().for_each(drop);
    for export in options.exports {
        if !export.forwarder {
            let name = export.target.as_bytes();
            shards[shard(name)].significant.insert(name);
        }
    }
    let (unique, section_names): (Vec<_>, Vec<_>) =
        scans.into_iter().flatten().map(|scan| (scan.unique, scan.section_names)).unzip();
    // The closure in rounds: each round's names are looked up in parallel,
    // the sections they define are marked, and the names new to the set are
    // the next round. A section's names are taken by whichever lookup marks
    // it first.
    let mut frontier: Vec<&[u8]> =
        (shards.par_iter()).flat_map_iter(|shard| shard.significant.iter().copied()).collect();
    while !frontier.is_empty() {
        let names: Vec<&[u8]> = (frontier.par_iter())
            .fold(Vec::new, |mut names, &name| {
                let shard = &shards[shard(name)];
                if let Some(targets) = shard.aliases.get(name) {
                    // Protect all fallback candidates conservatively, including
                    // those hidden by a strong definition or another weak alias.
                    names.extend(targets.iter().copied());
                }
                let mut mark = |(oi, si): At| {
                    let flag = &unique[oi][si];
                    if !flag.load(Ordering::Relaxed) && !flag.swap(true, Ordering::Relaxed) {
                        // Local aliases inside a discarded COMDAT must also keep the
                        // selected definition's address distinct.
                        names.extend(section_names[oi].of(si).iter().copied());
                    }
                };
                if let Some(defined) = shard.definitions.more.get(name) {
                    defined.iter().copied().for_each(&mut mark);
                } else if let Some(&first) = shard.definitions.first.get(name) {
                    mark(first);
                }
                names
            })
            .reduce(Vec::new, |mut names, more| {
                names.extend(more);
                names
            });
        let buckets: Vec<[Vec<&[u8]>; SHARDS]> = (names.par_chunks(4096))
            .map(|chunk| {
                let mut buckets: [Vec<&[u8]>; SHARDS] = std::array::from_fn(|_| Vec::new());
                for &name in chunk {
                    buckets[shard(name)].push(name);
                }
                buckets
            })
            .collect();
        frontier = (shards.par_iter_mut().enumerate())
            .flat_map_iter(|(index, shard)| {
                (buckets.iter().flat_map(|buckets| buckets[index].iter().copied()))
                    .filter(|&name| shard.significant.insert(name))
                    .collect::<Vec<_>>()
            })
            .collect();
    }
    Ok(unique.into_par_iter().map(|flags| flags.into_iter().map(AtomicBool::into_inner).collect()).collect())
}

/// Safe ICF protects every significant address; All additionally folds code and vtables.
pub fn constraints(
    objects: &[CoffObject<'_>],
    roles: &[Vec<Option<bald_pe_comdat::Comdat<'_>>>],
    kept: &[Vec<bool>],
    options: IcfOptions<'_>,
) -> Result<Option<Vec<Vec<bool>>>> {
    let safe = options.mode == bald_pe_write_plan::IcfMode::Safe;
    if !safe
        && !objects.iter().enumerate().any(|(oi, object)| {
            roles[oi].iter().enumerate().any(|(si, role)| {
                kept[oi][si]
                    && bald_pe_icf_candidates::eligible(object, si, role)
                    && !bald_pe_icf_candidates::ignores_significance(object, si, role)
            })
        })
    {
        return Ok(None);
    }
    let mut unique = keep_unique(objects, options)?;
    if !safe {
        unique.par_iter_mut().zip(objects).zip(roles).for_each(|((unique, object), roles)| {
            for (si, role) in roles.iter().enumerate() {
                if bald_pe_icf_candidates::ignores_significance(object, si, role) {
                    unique[si] = false;
                }
            }
        });
    }
    Ok(Some(unique))
}
