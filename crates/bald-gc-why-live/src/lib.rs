use anyhow::Result;
use bald_binary_read::endian::Endian;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_elf_types::SHF_ALLOC;
use bald_input_types::{FileRef, InputSectionId, InputSymbolId, SymbolId};
use bald_resolve_types::{Definition, Resolution};
use bald_section_class::{SHF_GNU_RETAIN, follows_owner, is_pinned_for};
use bald_symbol_pattern::Pattern;

/// `--why-live=<glob>`: the chain of references that kept a symbol in the
/// output.
///
/// Answered after the mark, from the relocations of the sections that
/// survived it, rather than by recording a predecessor during the hot mark.
pub struct LiveChain {
    /// The symbol the pattern matched.
    pub symbol: Vec<u8>,
    /// The matched symbol's section. Keeping it separate makes an empty live
    /// chain unrepresentable.
    pub section: InputSectionId,
    /// Each referrer in turn, ending at a root when this is non-empty.
    pub referrers: Vec<InputSectionId>,
    /// Why the last step is live at all, when that can be named.
    pub root_reason: &'static str,
}

pub fn why_live(
    files: &[FileRef],
    resolution: &Resolution,
    discarded: &[Option<Vec<bool>>],
    entry: &[u8],
    patterns: &[String],
    lld: bool,
) -> Result<Vec<LiveChain>> {
    let live = |section: InputSectionId| -> bool {
        discarded
            .get(section.file().index())
            .and_then(|m| m.as_ref())
            .and_then(|m| m.get(section.section().index()))
            .is_none_or(|dead| !*dead)
    };
    // Reverse edges over the live graph only: who still references each
    // section. One pass over the relocations that survived.
    let mut referrers = Referrers::default();
    let mut add_reference = |source, target| {
        if target != source && live(source) && live(target) {
            let list = referrers.entry(target).or_default();
            // Sources come nearly in order; the walk below skips what repeats.
            if list.last() != Some(&source) {
                list.push(source);
            }
        }
    };
    for (fi, obj) in files.iter().enumerate() {
        for si in 0..obj.sections.len() {
            let source = InputSectionId::from_usize_unchecked(fi, si);
            // Only allocated, live sections can carry retaining edges.
            if obj.sections[si].sh_flags & SHF_ALLOC == 0 || !live(source) {
                continue;
            }
            let name = obj.section_name(&obj.sections[si]);
            if name == b".sframe" {
                // Descriptive unwind records have no reachability edges.
                continue;
            }
            if obj.is_eh_frame(name) {
                let mut scratch = Vec::new();
                let relas = obj.relas_for(si)?.in_offset_order(&mut scratch);
                let mut cursor = 0;
                for record in bald_eh_frame_read::records(
                    obj.section_bytes(si)?,
                    if obj.big_endian { Endian::Big } else { Endian::Little },
                ) {
                    let Ok(bald_eh_frame_read::Entry::Record(record)) = record else {
                        if let Ok(bald_eh_frame_read::Entry::Terminator { offset }) = record {
                            for r in &relas.slice(cursor..) {
                                if r.r_offset >= (offset + 4) as u64 {
                                    break;
                                }
                                if r.rtype() != 0
                                    && let Some(target) = resolution.input_section(files, fi, r.sym() as usize)
                                {
                                    add_reference(source, target);
                                }
                            }
                        }
                        break;
                    };
                    if record.format() != bald_eh_frame_read::Format::Dwarf32 {
                        break;
                    }
                    // As the collector does, skip what precedes an FDE's function.
                    let fields = if record.is_fde() { record.id_offset() + 4 } else { record.offset() };
                    while cursor < relas.len() && relas.at(cursor).r_offset < fields as u64 {
                        cursor += 1;
                    }
                    let start = cursor;
                    while cursor < relas.len() && relas.at(cursor).r_offset < record.end() as u64 {
                        cursor += 1;
                    }
                    let mut edges = relas.slice(start..cursor).iter();
                    let from = if record.is_cie() {
                        // GC roots personality references from CIEs directly.
                        source
                    } else {
                        // A live function keeps its FDE's LSDA, never the reverse.
                        let Some(first) = edges.next() else { continue };
                        let Some(function) = resolution.input_section(files, fi, first.sym() as usize) else {
                            continue;
                        };
                        function
                    };
                    for rela in edges {
                        if let Some(target) = resolution.input_section(files, fi, rela.sym() as usize) {
                            add_reference(from, target);
                        }
                    }
                }
                continue;
            }
            for rela in obj.relas_for(si)? {
                let Some(target) = resolution.input_section(files, fi, SymbolId::from_u32(rela.sym()).index()) else {
                    continue;
                };
                add_reference(source, target);
            }
        }
    }

    let entry_section = resolution.lookup(entry).and_then(|g| {
        g.def
            .section()
            .and_then(|r| files[r.file.index()].sym_real_section(r.sym.index()).map(|s| InputSectionId::new(r.file, s)))
    });
    let forced: FxHashSet<_> = resolution
        .globals
        .iter()
        .filter_map(|global| {
            if global.strong_ref() != Some(bald_resolve_types::StrongReference::Forced) {
                return None;
            }
            let Definition::Section(origin) = global.def else { return None };
            files[origin.file.index()]
                .sym_real_section(origin.sym.index())
                .map(|section| InputSectionId::new(origin.file, section))
        })
        .collect();
    let known_root = |section: InputSectionId| {
        let object = files[section.file().index()];
        let header = &object.sections[section.section().index()];
        if Some(section) == entry_section {
            Some("the entry point")
        } else if forced.contains(&section) {
            Some("an undefined command line flag")
        } else if header.sh_flags & SHF_GNU_RETAIN != 0 {
            Some("retained (SHF_GNU_RETAIN)")
        } else if !(lld && follows_owner(header)) && is_pinned_for(object.section_name(header), header, lld) {
            Some("a section garbage collection never removes")
        } else {
            None
        }
    };
    let paths = Paths::new(&referrers, |section| known_root(section).is_some());
    let patterns: Vec<Pattern> = patterns.iter().map(|p| Pattern::parse(p)).collect();
    let patterns = bald_version_wildcards::rules::Rules::last(&patterns);
    let mut out = Vec::new();
    let globals = resolution.globals.iter().filter_map(|global| {
        let Definition::Section(origin) = global.def else { return None };
        Some((global.name(), origin))
    });
    let locals = files.iter().enumerate().flat_map(|(fi, object)| {
        object.symbols[..object.first_global].iter().enumerate().filter_map(move |(si, symbol)| {
            let name = object.sym_name(symbol);
            (!name.is_empty() && symbol.sym_type() != bald_elf_types::STT_SECTION)
                .then_some((name, InputSymbolId::from_usize_unchecked(fi, si)))
        })
    });
    for (name, origin) in globals.chain(locals) {
        if !patterns.matches(name) {
            continue;
        }
        let Some(shndx) = files[origin.file.index()].sym_real_section(origin.sym.index()) else { continue };
        let section = InputSectionId::new(origin.file, shndx);
        if !live(section) {
            continue;
        }
        let chain_referrers = paths.to_end(section);
        let root = chain_referrers.last().copied().unwrap_or(section);
        let root_reason = known_root(root).unwrap_or("a root of the link");
        out.push(LiveChain { symbol: name.to_vec(), section, referrers: chain_referrers, root_reason });
    }
    out.sort_by(|a, b| a.symbol.cmp(&b.symbol));
    Ok(out)
}

/// Live sections by the live sections that refer to them.
type Referrers = FxHashMap<InputSectionId, Vec<InputSectionId>>;

/// The way back from each section to the nearest end: a section that is a root or that nothing live
/// references. Any one chain answers why a symbol is present.
///
/// An export or a script can keep sections that only refer to each other. Of each such cycle that nothing else
/// refers to, the first section in input order is an end.
struct Paths(FxHashMap<InputSectionId, InputSectionId>);

impl Paths {
    /// One breadth-first search from all ends finds how far each section is from one. A search for each
    /// symbol would take as many walks of the graph as a glob matches symbols.
    fn new(referrers: &Referrers, root: impl Fn(InputSectionId) -> bool) -> Self {
        let mut references = Referrers::default();
        for (&target, sources) in referrers {
            for &source in sources {
                references.entry(source).or_default().push(target);
            }
        }
        let sources = references.keys().filter(|section| !referrers.contains_key(section));
        let ends = sources.chain(referrers.keys().filter(|&&section| root(section))).copied().collect();
        let (mut distance, mut next) = (FxHashMap::default(), FxHashMap::default());
        search(&references, ends, &mut distance);
        let mut endless: Vec<_> = referrers.keys().copied().filter(|section| !distance.contains_key(section)).collect();
        endless.sort_unstable();
        // The first section of each search that reaches new ones. A search from outside a cycle never reaches
        // it, so if a cycle refers to one of these, the cycle's own is later.
        let mut seen = distance.clone();
        endless.retain(|&section| {
            let new = !seen.contains_key(&section);
            if new {
                search(&references, vec![section], &mut seen);
            }
            new
        });
        let mut seen = distance.clone();
        let mut ends = Vec::new();
        for &section in endless.iter().rev() {
            if !seen.contains_key(&section) {
                search(&references, vec![section], &mut seen);
                ends.push(section);
            }
        }
        // Those with an end that is no cycle keep to it.
        steps(referrers, &distance, &mut next);
        search(&references, ends, &mut distance);
        steps(referrers, &distance, &mut next);
        Self(next)
    }

    /// The referrers from `section` back to its end, which is the last of them. None if it is one itself.
    fn to_end(&self, section: InputSectionId) -> Vec<InputSectionId> {
        std::iter::successors(self.0.get(&section), |at| self.0.get(at)).copied().collect()
    }
}

/// From each section that has no `next` yet, step to the first of its nearest referrers.
fn steps(
    referrers: &Referrers,
    distance: &FxHashMap<InputSectionId, usize>,
    next: &mut FxHashMap<InputSectionId, InputSectionId>,
) {
    for (section, sources) in referrers {
        if let Some(closer) = distance.get(section).and_then(|further| further.checked_sub(1))
            && let Some(&source) = sources.iter().find(|&source| distance.get(source) == Some(&closer))
        {
            next.entry(*section).or_insert(source);
        }
    }
}

/// Add how far the sections that are not in `distance` yet are from the nearest of `ends`.
fn search(references: &Referrers, ends: Vec<InputSectionId>, distance: &mut FxHashMap<InputSectionId, usize>) {
    distance.extend(ends.iter().map(|&end| (end, 0)));
    let mut queue = std::collections::VecDeque::from(ends);
    while let Some(at) = queue.pop_front() {
        let further = distance[&at] + 1;
        for &target in references.get(&at).into_iter().flatten() {
            distance.entry(target).or_insert_with(|| {
                queue.push_back(target);
                further
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What a search of its own finds for `section`: the way to the first of the nearest ends, by the first
    /// referrers. `Err` with all that it reaches if there is no end.
    fn searched(
        referrers: &Referrers,
        root: impl Fn(InputSectionId) -> bool,
        section: InputSectionId,
    ) -> Result<Vec<InputSectionId>, FxHashSet<InputSectionId>> {
        let mut paths = std::collections::VecDeque::from([vec![section]]);
        let mut seen = FxHashSet::from_iter([section]);
        while let Some(path) = paths.pop_front() {
            let at = path[path.len() - 1];
            let Some(sources) = referrers.get(&at).filter(|_| !root(at)) else { return Ok(path[1..].to_vec()) };
            for &next in sources.iter().filter(|&&next| seen.insert(next)) {
                paths.push_back(path.iter().copied().chain([next]).collect());
            }
        }
        Err(seen)
    }

    #[test]
    fn one_search_finds_the_chains_that_a_search_for_each_symbol_does() {
        let id = |section: usize| InputSectionId::from_usize_unchecked(0, section);
        let mut state = 1u64;
        let mut random = |below: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as usize % below
        };
        let mut endless = 0;
        for round in 0..1000 {
            let sections = 2 + random(30);
            let mut referrers = Referrers::default();
            for _ in 0..random(4 * sections) {
                let (source, target) = (random(sections), random(sections));
                if source != target {
                    referrers.entry(id(target)).or_default().push(id(source));
                }
            }
            let roots: Vec<_> = (0..round % 3).map(|_| id(random(sections))).collect();
            let root = |section| roots.contains(&section);
            let paths = Paths::new(&referrers, root);
            for section in (0..sections).map(id) {
                let found = paths.to_end(section);
                match searched(&referrers, root, section) {
                    Ok(chain) => assert_eq!(found, chain, "{referrers:?} {roots:?} {section:?}"),
                    Err(reached) => {
                        endless += 1;
                        let mut at = section;
                        for &next in &found {
                            assert!(referrers[&at].contains(&next));
                            at = next;
                        }
                        // The end is the first section of a cycle that nothing else refers to.
                        let cycle = searched(&referrers, root, at).unwrap_err();
                        assert!(reached.contains(&at) && paths.to_end(at).is_empty());
                        assert_eq!(cycle.iter().min(), Some(&at));
                        assert!(cycle.iter().all(|&of| searched(&referrers, root, of) == Err(cycle.clone())));
                    }
                }
            }
        }
        assert!(endless > 100);
    }
}
