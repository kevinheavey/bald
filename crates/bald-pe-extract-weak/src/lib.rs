//! Which names lld-link's archive extraction treats as given by the input
//! objects' COFF weak externals.
use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_types::{ArchiveSymbols, DefinitionSlots, ParsedCoff};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// Two passes over the same objects. Generated references can arrive later
/// than definitions, but both passes must cover all the objects.
///
/// ```compile_fail,E0308
/// use bald_pe_extract_types::DefinitionSlots;
/// use bald_pe_extract_weak::WeakInputs;
/// let refs = [3, 4];
/// let defs = DefinitionSlots::derive(&refs, 5, |slot| slot == 4).unwrap();
/// let _ = WeakInputs::new(&[], &[], &refs, &defs);
/// ```
pub struct WeakInputs<'r, 'a> {
    objects: &'r [ParsedCoff<'a>],
    summaries: &'r [Arc<ArchiveSymbols>],
    definitions: &'r [usize],
    references: &'r [usize],
}

impl<'r, 'a> WeakInputs<'r, 'a> {
    pub fn new(
        objects: &'r [ParsedCoff<'a>],
        summaries: &'r [Arc<ArchiveSymbols>],
        definitions: &'r DefinitionSlots,
        references: &'r [usize],
    ) -> Option<Self> {
        let definitions = definitions.as_slice();
        let count = objects.len();
        (summaries.len() == count && definitions.len() == count && references.len() == count).then_some(Self {
            objects,
            summaries,
            definitions,
            references,
        })
    }

    /// lld-link pulls no member for a name an object already gives a
    /// weak alias. Only when both the strong reference and defining archive
    /// precede the first weak alias was the member already queued.
    pub fn definitions(
        self,
        par: &bald_par::Par,
        definers: &[Option<(usize, u64)>],
        names: &mut ArchiveNames<'a>,
    ) -> Vec<usize> {
        intern_weak(par, self.objects, self.summaries, names);
        if self.summaries.iter().all(|symbols| symbols.weak_indices.is_empty()) {
            return Vec::new();
        }
        // Each name's earliest command-line position as a weak one, by ID.
        const NEVER: usize = usize::MAX;
        let first_weak: Vec<AtomicUsize> =
            par.into_iter(0..names.symbol_count()).map(|_| AtomicUsize::new(NEVER)).collect();
        par.iter(self.summaries).zip(self.definitions).for_each(|(symbols, &slot)| {
            if !symbols.weak_indices.is_empty() {
                for &id in symbols.weak_ids.get().expect("interned above") {
                    first_weak[id].fetch_min(slot, Relaxed);
                }
            }
        });
        let earlier: Vec<Vec<usize>> = (par.iter(self.objects).zip(self.summaries).zip(self.references))
            .map(|((object, symbols), &slot)| {
                // Members committed before codegen loaded after the command line;
                // their archive slot is not the arrival of their undefineds.
                // A generated object's definitions stand for the original IR, but
                // its newly emitted references arrive after the native weak aliases.
                if object.origin.archive_name_len() != 0 {
                    return Vec::new();
                }
                let queued = |id: &usize| {
                    // Almost no reference is to a weak name.
                    let weak = first_weak[*id].load(Relaxed);
                    weak != NEVER
                        && definers.get(*id).copied().flatten().is_some_and(|(archive, _)| slot.max(archive) < weak)
                };
                symbols.undefined.iter().copied().filter(queued).collect()
            })
            .collect();
        for id in earlier.into_iter().flatten() {
            first_weak[id].store(NEVER, Relaxed);
        }
        par.iter(&first_weak).enumerate().filter(|(_, first)| first.load(Relaxed) != NEVER).map(|(id, _)| id).collect()
    }
}

/// Give each of `summaries` its objects' weak names' IDs. Nearly all are
/// known already, and looked up in parallel.
pub fn intern_weak<'a>(
    par: &bald_par::Par,
    objects: &[ParsedCoff<'a>],
    summaries: &[Arc<ArchiveSymbols>],
    names: &mut ArchiveNames<'a>,
) {
    let known = &*names;
    let rest: Vec<usize> = (par.iter(objects).zip(summaries).enumerate())
        .filter(|(_, (object, symbols))| {
            let weak = symbols.weak_indices.iter();
            symbols.weak_ids.get().is_none()
                && match weak.map(|&index| known.lookup(object.symbol_name(&object.symbols.at(index)))).collect() {
                    Some(ids) => symbols.weak_ids.set(ids).is_err(),
                    None => true,
                }
        })
        .map(|(at, _)| at)
        .collect();
    let batch = (par.iter(&rest)).map(|&at| {
        let object = &objects[at];
        let name = |&index: &usize| std::borrow::Cow::Borrowed(object.symbol_name(&object.symbols.at(index)));
        summaries[at].weak_indices.iter().map(name).collect()
    });
    let batch: Vec<Vec<std::borrow::Cow<'a, [u8]>>> = batch.collect();
    let ids = names.intern_all(par, bald_parallel_write::par_flatten(par, batch));
    let mut ids = &ids[..];
    for symbols in rest.into_iter().map(|at| &summaries[at]) {
        let own = ids.split_off(..symbols.weak_indices.len()).expect("each name has its ID");
        symbols.weak_ids.get_or_init(|| own.to_vec());
    }
}
