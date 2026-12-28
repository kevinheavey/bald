//! Name slots shared by the first read and later passes of a GNU group.
use super::{Interest, Names, Par, SharedObject, preparation};
use bald_input_name::{NameHashKeys, name_bytes_hash, name_confirm};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, Roots};
use bald_resolve_types::WrapRenames;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use std::sync::Arc;

/// A selection that cannot gain inputs or pass its catalog to another link.
pub type FixedInputs<'a> = (&'a Roots<'a>, &'a WrapRenames<'a>);
type Rows = Arc<Vec<Vec<usize>>>;

impl Interest {
    /// Extend the selection's catalog to every as-needed library, keeping
    /// any existing slots (including those already recorded in file seeds).
    pub fn extend_groups<'link, T: ExtractionInput<'link>>(
        &mut self,
        par: &Par,
        keys: &NameHashKeys,
        libraries: &[(usize, &SharedObject<'link>)],
        weak: bool,
        (indexes, slots): (&mut Arc<Vec<usize>>, &mut Rows),
        (files, fixed): (&[T], Option<FixedInputs<'_>>),
    ) {
        self.hits = Arc::default();
        let names = Arc::make_mut(&mut self.names);
        names.track_weak |= weak;
        let positions = || Arc::new(libraries.iter().map(|&(i, _)| i).collect());
        let total = libraries.iter().map(|(_, dso)| dso.defs.len()).sum::<usize>();
        if total >= 4096
            && let Some(inputs) = fixed
            && let Some((subset, rows)) = fixed_groups(par, keys, files, inputs, libraries, total)
        {
            *names = subset;
            *indexes = positions();
            *slots = Arc::new(rows);
            return;
        }
        let largest = libraries.iter().map(|(_, dso)| dso.defs.len()).max().unwrap_or(0);
        names.resize_for(total, largest);
        let mut old = Arc::unwrap_or_clone(std::mem::take(indexes)).into_iter().peekable();
        let mut old_slots = Arc::unwrap_or_clone(std::mem::take(slots)).into_iter();
        *indexes = positions();
        // Hash and enter new libraries' names in parallel.
        let reused: Vec<bool> = libraries.iter().map(|&(library, _)| old.next_if_eq(&library).is_some()).collect();
        let fresh: Vec<_> = libraries.iter().zip(&reused).filter(|pair| !*pair.1).map(|(pair, _)| pair.1).collect();
        let mut entered = names.insert_all(par, &preparation::hashes(par, keys, &fresh)).into_iter();
        *slots = Arc::new(
            reused
                .iter()
                .map(|&reused| match reused {
                    true => old_slots.next().unwrap(),
                    false => entered.next().unwrap(),
                })
                .collect(),
        );
        debug_assert!(old.next().is_none());
    }
}

/// Upper bound on the names a demand scan can look up. Only a clear
/// bit excludes a name. Collisions still go through the full catalog.
struct Queries {
    words: Vec<u64>,
    remaining: usize,
}

impl Queries {
    fn add(&mut self, hashes: impl ExactSizeIterator<Item = u64>) -> Option<()> {
        self.remaining = self.remaining.checked_sub(hashes.len())?;
        let mask = self.words.len() - 1;
        for hash in hashes {
            self.words[hash as usize >> 6 & mask] |= 1u64.wrapping_shl(hash as u32);
        }
        Some(())
    }

    fn possible(&self, hash: u64) -> bool {
        self.words[hash as usize >> 6 & (self.words.len() - 1)] & 1u64.wrapping_shl(hash as u32) != 0
    }
}

/// In a native link with fixed inputs, every possible demand comes from
/// an input, a library reference or a root. Include *all* archive members
/// and libraries, even the ones a particular group pass cannot see.
/// Script events, plugins and native version aliases can add other names.
fn fixed_groups<'link, T: ExtractionInput<'link>>(
    par: &Par,
    keys: &NameHashKeys,
    files: &[T],
    (roots, renames): FixedInputs<'_>,
    libraries: &[(usize, &SharedObject<'link>)],
    total: usize,
) -> Option<(Names, Vec<Vec<usize>>)> {
    let lto = roots.lto;
    if !roots.definitions.is_empty()
        || lto.count != 0
        || lto.ir.is_some()
        || lto.library_rescan.is_some()
        || roots.expressions.is_some_and(|p| {
            !p.provides.is_empty() || !p.externs.is_empty() || !p.reads.is_empty() || !p.late_names.is_empty()
        })
    {
        return None;
    }
    // Prefer parallel insertion for dense imports. Leave room for
    // archive members on small links, and bound the bit set to 256 KiB.
    let limit = (total - total / 3).clamp(8192, 65536);
    let mut queries = Queries { words: vec![0; limit.next_power_of_two() / 2], remaining: limit };
    // Use the same cheap routing hash as the parser's GsymMeta.h.
    // The full keyed hash is only needed for possible matches.
    for names in [roots.forced, roots.undefined] {
        queries.add(names.iter().map(|name| name_bytes_hash(name.as_bytes())))?;
    }
    for (&from, &to) in renames.iter() {
        queries.add([name_bytes_hash(from), name_bytes_hash(to)].into_iter())?;
    }
    for file in files {
        if file.is_plugin_input() || !file.extraction_queries_complete() {
            return None;
        }
        let meta = match file.unfiltered_view() {
            ExtractionView::Object(object) => {
                if object.versioned_globals {
                    return None;
                }
                let globals = object.symbols.len().saturating_sub(object.first_global);
                object.gsym_meta_all().get(..globals)?
            }
            ExtractionView::Summary { syms, meta, .. } => {
                if syms.len() != meta.len() {
                    return None;
                }
                meta
            }
            ExtractionView::Dso(dso) => {
                queries.add(dso.refs.iter().map(|r| name_bytes_hash(r.name)))?;
                continue;
            }
        };
        queries.add(meta.iter().map(|m| m.h))?;
    }
    // Keep an entry for every key in definition order. All excluded
    // definitions can share one slot since its history stays empty.
    let used = limit - queries.remaining;
    let mut names = Names::new(used, used, false);
    let idle = names.inactive_slot();
    let mut slots = Vec::with_capacity(libraries.len());
    let matches = |name: &[u8]| queries.possible(name_bytes_hash(name));
    for (_, dso) in libraries {
        let mut assign = |name: &[u8]| names.insert(name_confirm(keys, name), name.len());
        let ids = match dso.defs.key_slice() {
            Some(list) if list.len() >= 8192 => {
                // Mark candidates in parallel in the output itself, then
                // replace every marker with a slot in definition order.
                let mut ids: Vec<_> = par
                    .iter(list)
                    .with_min_len(512)
                    .map(|&name| if matches(name) { usize::MAX } else { idle })
                    .collect();
                for (id, name) in ids.iter_mut().zip(list) {
                    if *id != idle {
                        *id = assign(name);
                    }
                }
                ids
            }
            _ => dso.defs.keys().map(|&name| if matches(name) { assign(name) } else { idle }).collect(),
        };
        slots.push(ids);
    }
    Some((names, slots))
}
