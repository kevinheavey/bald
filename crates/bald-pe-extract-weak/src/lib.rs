//! Which names lld-link's archive extraction treats as given by the input
//! objects' COFF weak externals.
use bald_pe_extract_types::names::ArchiveNames;
use bald_pe_extract_types::{ArchiveSymbols, DefinitionSlots, ParsedCoff};
use std::sync::Arc;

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
    pub fn definitions(self, definers: &[Option<(usize, u64)>], names: &mut ArchiveNames<'_>) -> Vec<usize> {
        let rows = self.objects.iter().zip(self.summaries);
        // Each weak name's earliest command-line position.
        let mut first_weak: rustc_hash::FxHashMap<usize, usize> = Default::default();
        for ((object, symbols), &slot) in rows.clone().zip(self.definitions) {
            if symbols.weak_indices.is_empty() {
                continue;
            }
            let ids = symbols.weak_ids.get_or_init(|| {
                (symbols.weak_indices.iter())
                    .map(|&index| names.intern(object.symbol_name(&object.symbols[index])))
                    .collect()
            });
            for &id in ids {
                first_weak.entry(id).and_modify(|first| *first = (*first).min(slot)).or_insert(slot);
            }
        }
        if first_weak.is_empty() {
            return Vec::new();
        }
        for ((object, symbols), &slot) in rows.zip(self.references) {
            // Members committed before codegen loaded after the command line;
            // their archive slot is not the arrival of their undefineds.
            // A generated object's definitions stand for the original IR, but
            // its newly emitted references arrive after the native weak aliases.
            if object.origin.archive_name_len() != 0 {
                continue;
            }
            for id in &symbols.undefined {
                if let Some(&weak) = first_weak.get(id)
                    && let Some((archive, _)) = definers.get(*id).copied().flatten()
                    && slot.max(archive) < weak
                {
                    first_weak.remove(id);
                }
            }
        }
        first_weak.into_keys().collect()
    }
}
