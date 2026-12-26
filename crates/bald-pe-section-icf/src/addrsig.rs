use anyhow::{Context, Result, ensure};
use bald_coff::{CoffObject, Names};
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use super::IcfOptions;

/// No entry, in a chain of them.
const NONE: u32 = u32::MAX;
/// Marks a name that the link's table lacks: the rest is its position in
/// `Scan::missing`, until `keep_unique` gives it an ID after the table's.
const MISSING: u32 = 1 << 31;

/// One object's sections' marks and names, by the names' IDs.
#[derive(Default)]
struct Scan<'a> {
    unique: Vec<AtomicBool>,
    /// The external names sections define, by section: of those that have
    /// several, and of those whose own mark tells whether they fold.
    defined: Vec<(u32, u32)>,
    /// Static weak defaults: a section defines the name for references, but
    /// the name is not one of its own.
    defaults: Vec<(u32, u32)>,
    significant: Vec<u32>,
    aliases: Vec<(u32, u32)>,
    missing: Vec<&'a [u8]>,
    error: Option<anyhow::Error>,
}

impl Scan<'_> {
    fn ids(&mut self) -> impl Iterator<Item = &mut u32> {
        let defined = self.defined.iter_mut().chain(&mut self.defaults).map(|(_, name)| name);
        let aliases = self.aliases.iter_mut().flat_map(|(from, to)| [from, to]);
        defined.chain(&mut self.significant).chain(aliases)
    }
}

/// One object's share of [`keep_unique`], where `matters` tells of a section
/// whether a mark keeps it from folding.
fn scan<'a>(
    object: &'a CoffObject<'a>,
    options: IcfOptions<'_>,
    names: Names<'_>,
    matters: impl Fn(usize) -> bool,
) -> Result<Scan<'a>> {
    let mut out =
        Scan { unique: (0..object.sections.len()).map(|_| AtomicBool::new(false)).collect(), ..Scan::default() };
    let ids = names.and_then(|names| object.name_ids(names.table()));
    let mut missing = Vec::new();
    let mut id = |index: usize| {
        let known = ids.and_then(|ids| ids.get(index)).copied().filter(|&id| id != u32::MAX);
        let name = || object.symbol_name(&object.symbols.at(index));
        let known = known.or_else(|| names.and_then(|names| names.lookup(name())).map(|id| id as u32));
        known.unwrap_or_else(|| {
            missing.push(name());
            MISSING | (missing.len() - 1) as u32
        })
    };
    let missing_section = || format!("{}: COFF symbol names a missing section during safe ICF", object.name);
    let mut mark = |out: &mut Scan<'a>, index: usize| {
        let symbol = &object.symbols.at(index);
        if symbol.section_number > 0 {
            let section = out.unique.get_mut(symbol.section_number as usize - 1);
            *section.with_context(missing_section)?.get_mut() = true;
        }
        if matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL) {
            out.significant.push(id(index));
        }
        anyhow::Ok(())
    };
    for section in object.addrsig_sections() {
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
            mark(&mut out, index as usize)?;
        }
    }
    if object.addrsig_sections().len() == 0 {
        // Without compiler evidence, references in this object can observe
        // addresses of definitions in any other object as well as its own.
        for index in 0..object.symbols.len() {
            mark(&mut out, index)?;
        }
    }
    for &index in &object.symbol_index().weaks {
        if let Some(target) = object.weak_fallback_index(SymbolId::from_u32(index)) {
            let fallback = object.symbols.get(target.index()).context("COFF weak alias names a missing symbol")?;
            let to = id(target.index());
            out.aliases.push((id(index as usize), to));
            if fallback.section_number > 0 && fallback.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
                ensure!(fallback.section_number as usize <= object.sections.len(), missing_section());
                out.defaults.push((fallback.section_number as u32 - 1, to));
            }
        }
    }
    // Most sections have one name. Those lead from it to no other, and four in
    // five of a C++ link's are copies that lost, or code: only a mark that
    // matters needs such a section's name.
    let mut several = vec![false; object.sections.len()];
    let mut one = vec![false; object.sections.len()];
    for external in object.externals() {
        if let Some(si) = external.section() {
            let one = one.get_mut(si).with_context(missing_section)?;
            several[si] |= std::mem::replace(one, true);
        }
    }
    // The name of a static weak default is no external of its section.
    out.defaults.iter().for_each(|&(section, _)| several[section as usize] = true);
    for external in object.externals() {
        let (index, Some(si)) = (external.index as usize, external.section()) else { continue };
        let significant = *out.unique[si].get_mut()
            || options.export_all && options.filter.allows(&object.name, object.symbol_name_of(external.index));
        let listed = several[si] || matters(si);
        if !significant && !listed {
            continue;
        }
        let name = id(index);
        if significant {
            out.significant.push(name);
        }
        if listed {
            out.defined.push((si as u32, name));
        }
    }
    out.defined.sort_by_key(|&(section, _)| section);
    out.missing = missing;
    Ok(out)
}

/// Entries by name ID, chained from each name's last: the order names and
/// their definitions are visited in does not matter to the fixed point.
struct ByName {
    last: Vec<AtomicU32>,
    before: Vec<AtomicU32>,
}

impl ByName {
    fn new(par: &bald_par::Par, names: usize, entries: &[(u32, u64)]) -> Self {
        let empty = |count| par.into_iter(0..count).with_min_len(4096).map(|_| AtomicU32::new(NONE)).collect();
        let (last, before): (Vec<_>, Vec<_>) = (empty(names), empty(entries.len()));
        par.iter(entries).enumerate().for_each(|(at, &(name, _))| {
            before[at].store(last[name as usize].swap(at as u32, Ordering::Relaxed), Ordering::Relaxed);
        });
        Self { last, before }
    }

    fn of<'e>(&'e self, entries: &'e [(u32, u64)], name: u32) -> impl Iterator<Item = u64> + 'e {
        let entry = |at: u32| (at != NONE).then_some(at as usize);
        let first = entry(self.last[name as usize].load(Ordering::Relaxed));
        std::iter::successors(first, move |&at| entry(self.before[at].load(Ordering::Relaxed))).map(|at| entries[at].1)
    }
}

/// Give the names the link's table lacks IDs after its own; returns the
/// count of all.
fn number_missing(par: &bald_par::Par, scans: &mut [Scan<'_>], known: usize) -> usize {
    let mut added: FxHashMap<&[u8], u32> = FxHashMap::default();
    let numbered: Vec<Vec<u32>> = (scans.iter())
        .map(|scan| {
            (scan.missing.iter())
                .map(|&name| {
                    let next = (known + added.len()) as u32;
                    *added.entry(name).or_insert(next)
                })
                .collect()
        })
        .collect();
    par.iter_mut(scans).zip(numbered).filter(|(_, numbers)| !numbers.is_empty()).for_each(|(scan, numbers)| {
        for id in scan.ids().filter(|id| **id & MISSING != 0) {
            *id = numbers[(*id & !MISSING) as usize];
        }
    });
    known + added.len()
}

fn keep_unique<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    options: IcfOptions<'a>,
    names: Names<'_>,
    matters: impl Fn(usize, usize) -> bool + Sync,
) -> Result<Vec<Vec<bool>>> {
    // Each object's marks, significant names, definitions and aliases are
    // its own: scan them in parallel. The fixed point below does not depend
    // on the order names are merged or visited in.
    let (alternates, scans) = par.join(
        |par| bald_coff_distinct_directives::alternate_names(par, objects),
        |par| {
            let scans = par.iter(objects).enumerate();
            let scans = scans.map(|(oi, object)| {
                let failed = |error| Scan { error: Some(error), ..Scan::default() };
                scan(object, options, names, |si| matters(oi, si)).unwrap_or_else(failed)
            });
            // Room for the command line's, below.
            let mut all = Vec::with_capacity(objects.len() + 1);
            scans.collect_into_vec(&mut all);
            all
        },
    );
    let alternates = alternates?;
    let mut scans: Vec<Scan<'a>> = scans;
    if let Some(error) = scans.iter_mut().find_map(|scan| scan.error.take()) {
        return Err(error);
    }
    // Command-line and directive names join as one more object's.
    let mut extra = Scan::default();
    let id = |extra: &mut Scan<'a>, name: &'a [u8]| {
        names.and_then(|names| names.lookup(name)).map_or_else(
            || {
                extra.missing.push(name);
                MISSING | (extra.missing.len() - 1) as u32
            },
            |id| id as u32,
        )
    };
    for export in options.exports.iter().filter(|export| !export.is_forwarder()) {
        let name = id(&mut extra, export.target_name());
        extra.significant.push(name);
    }
    for &(from, to) in &alternates {
        let alias = (id(&mut extra, from), id(&mut extra, to));
        extra.aliases.push(alias);
    }
    scans.push(extra);
    let known = names.map_or(0, |names| names.count());
    ensure!(known < MISSING as usize / 2, "too many symbol names for ICF");
    let count = number_missing(par, &mut scans, known);
    let place = |object: usize, section: u32| (object as u64) << 32 | u64::from(section);
    let definitions: Vec<(u32, u64)> = (par.iter(&scans).enumerate())
        .flat_map_iter(|(oi, scan)| {
            scan.defined.iter().chain(&scan.defaults).map(move |&(section, name)| (name, place(oi, section)))
        })
        .collect();
    let aliases: Vec<(u32, u64)> =
        par.iter(&scans).flat_map_iter(|scan| scan.aliases.iter().map(|&(from, to)| (from, u64::from(to)))).collect();
    ensure!(definitions.len().max(aliases.len()) < NONE as usize, "too many definitions for ICF");
    let (defined, aliased) =
        par.join(|par| ByName::new(par, count, &definitions), |par| ByName::new(par, count, &aliases));
    let significant: Vec<AtomicBool> =
        par.into_iter(0..count).with_min_len(4096).map(|_| AtomicBool::new(false)).collect();
    let fresh = |name: u32| {
        let flag = &significant[name as usize];
        !flag.load(Ordering::Relaxed) && !flag.swap(true, Ordering::Relaxed)
    };
    // The closure in rounds: the sections that each round's names define are
    // marked, and the names new to the set are the next round. A section's
    // names are taken by whichever lookup marks it first.
    let mut frontier: Vec<u32> =
        par.iter(&scans).flat_map_iter(|scan| scan.significant.iter().copied().filter(|&name| fresh(name))).collect();
    while !frontier.is_empty() {
        frontier = par
            .iter(&frontier)
            .with_min_len(64)
            .fold(Vec::new, |mut next, &name| {
                // Protect all fallback candidates conservatively, including
                // those hidden by a strong definition or another weak alias.
                next.extend(aliased.of(&aliases, name).map(|to| to as u32).filter(|&to| fresh(to)));
                for at in defined.of(&definitions, name) {
                    let (scan, section) = (&scans[(at >> 32) as usize], at as u32);
                    let flag = &scan.unique[section as usize];
                    if !flag.load(Ordering::Relaxed) && !flag.swap(true, Ordering::Relaxed) {
                        // Local aliases inside a discarded COMDAT must also keep the
                        // selected definition's address distinct.
                        let start = scan.defined.partition_point(|&(other, _)| other < section);
                        let own = scan.defined[start..].iter().take_while(|&&(other, _)| other == section);
                        next.extend(own.map(|&(_, name)| name).filter(|&name| fresh(name)));
                    }
                }
                next
            })
            .reduce(Vec::new, |mut names, more| {
                names.extend(more);
                names
            });
    }
    scans.pop();
    Ok(par.into_iter(scans).map(|scan| scan.unique.into_iter().map(AtomicBool::into_inner).collect()).collect())
}

/// Safe ICF protects every significant address; All additionally folds code and vtables.
pub fn constraints<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<bald_pe_comdat::Comdat>>],
    kept: &[Vec<bool>],
    options: IcfOptions<'a>,
    names: Names<'_>,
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
    let matters = |oi: usize, si: usize| {
        let role = &roles[oi][si];
        kept[oi][si]
            && bald_pe_icf_candidates::eligible(&objects[oi], si, role)
            && (safe || !bald_pe_icf_candidates::ignores_significance(&objects[oi], si, role))
    };
    // Without the leader's name, which is anywhere in memory: only a marked
    // section's is asked for.
    let may_matter = |oi: usize, si: usize| {
        kept[oi][si]
            && bald_pe_icf_candidates::eligible(&objects[oi], si, &roles[oi][si])
            && (safe || !bald_pe_icf_candidates::is_code_or_unwind(&objects[oi], si))
    };
    let mut unique = keep_unique(par, objects, options, names, may_matter)?;
    if !safe {
        par.iter_mut(&mut unique).enumerate().for_each(|(oi, unique)| {
            // Those that were not kept fold with nothing, marked or not.
            for (si, unique) in unique.iter_mut().enumerate().filter(|(si, unique)| **unique && kept[oi][*si]) {
                *unique = matters(oi, si);
            }
        });
    }
    Ok(Some(unique))
}
