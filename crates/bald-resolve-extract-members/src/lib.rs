//! Immutable archive-member lookup keys, reusable after definition-state reset.

pub mod metadata;
use bald_fill_regions::{append, chunk_lens};
use bald_input_name::NameHashKeys;
use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, LazyKind, LazyRows};
use bald_performance_policy::extraction::PRODUCTION as EXTRACTION;
use bald_resolve_extract_queue::QueueEntry;
use bald_resolve_extract_shadows::DsoShadows;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_lazy_table::{EntryRef, LazyTable};
use bald_resolve_types::{name_confirm, name_hash};
use rayon::iter::{IndexedParallelIterator, ParallelIterator};

/// Every lazy member's symbols, resolved against the extraction table in
/// symbol order. Undefined names are resolved after --wrap renaming. A large
/// table resolves every member up front, in parallel; otherwise a member is
/// resolved when the drain first scans it, so the many never extracted cost
/// nothing.
pub struct ResolvedMembers<'r, 'link, 'table> {
    starts: Vec<usize>,
    entries: Vec<Option<EntryRef<'table>>>,
    /// `entries` once [`ResolvedMembers::publish`] moved them to the link.
    published: Option<&'table [Option<EntryRef<'table>>]>,
    on_demand: Option<OnDemand<'r, 'link, 'table>>,
}

/// The rows of an eager [`ResolvedMembers`], without what it borrows.
pub struct Rows<'table> {
    entries: Vec<Option<EntryRef<'table>>>,
    published: Option<&'table [Option<EntryRef<'table>>]>,
}

struct OnDemand<'r, 'link, 'table> {
    cells: Vec<bald_par::Once<Box<[Option<EntryRef<'table>>]>>>,
    syms: Vec<LazyRows<'link>>,
    resolver: MemberResolver<'r, 'link, 'table>,
}

pub struct MemberResolver<'r, 'link, 'table> {
    pub name_hash_keys: &'r NameHashKeys,
    pub lazy_metadata: &'r [(&'link [GsymMeta], usize)],
    pub lazy: &'table LazyTable,
    pub rename: &'r (dyn Fn(&[u8]) -> Option<&'link [u8]> + Sync),
    pub has_wrap: bool,
    pub shadows: &'r DsoShadows,
}

impl<'link, 'table> MemberResolver<'_, 'link, 'table> {
    fn resolve(&self, index: usize, start: usize, syms: LazyRows<'link>, slots: &mut [Option<EntryRef<'table>>]) {
        // Static links keep the plain loop: no per-symbol shadow test.
        let shadows = !self.shadows.is_empty();
        let flags = self.lazy_metadata[index].0.first().map_or(0, |meta| meta.flags);
        let plugin =
            !self.lazy.order().is_lld() && flags & (GsymMeta::PLUGIN_IR_SOURCE | GsymMeta::NATIVE_PLUGIN_SUMMARY) != 0;
        let args = (index, start, syms, slots);
        match (shadows, self.lazy.filters_definitions(), plugin) {
            (false, false, false) => self.resolve_filtered::<false, false, false>(args),
            (false, false, true) => self.resolve_filtered::<false, false, true>(args),
            (false, true, false) => self.resolve_filtered::<false, true, false>(args),
            (false, true, true) => self.resolve_filtered::<false, true, true>(args),
            (true, false, false) => self.resolve_filtered::<true, false, false>(args),
            (true, false, true) => self.resolve_filtered::<true, false, true>(args),
            (true, true, false) => self.resolve_filtered::<true, true, false>(args),
            (true, true, true) => self.resolve_filtered::<true, true, true>(args),
        }
    }

    fn resolve_filtered<const SHADOWS: bool, const FILTER: bool, const PLUGIN: bool>(
        &self,
        (index, start, syms, slots): (usize, usize, LazyRows<'link>, &mut [Option<EntryRef<'table>>]),
    ) {
        let metadata = self.lazy_metadata[index].0.get(start..).unwrap_or_default();
        let rows = slots.len().min(syms.len().saturating_sub(start)).min(metadata.len());
        for (row, (slot, meta)) in slots[..rows].iter_mut().zip(metadata).enumerate() {
            // An archive scan records each row's kind and name length in its
            // metadata: the summary row is read only for a --wrap rename.
            let kind = match meta.lazy_kind() {
                Some(kind) => kind,
                None => syms[start + row].kind(),
            };
            let len = || match meta.lazy_kind() {
                Some(_) => meta.len as usize,
                None => syms[start + row].name().len(),
            };
            *slot = match kind {
                LazyKind::WeakUndef if self.lazy.order().is_lld() => self.lazy.entry(meta.h, meta.c, len()),
                LazyKind::WeakUndef => None,
                LazyKind::StrongUndef if meta.flags & GsymMeta::REGISTER_REFERENCE != 0 => None,
                LazyKind::StrongUndef if self.has_wrap => {
                    let name = syms[start + row].name();
                    match (self.rename)(name) {
                        Some(renamed) => self.lazy.entry(
                            name_hash(renamed),
                            name_confirm(self.name_hash_keys, renamed),
                            renamed.len(),
                        ),
                        None => self.lazy.entry(meta.h, meta.c, name.len()),
                    }
                }
                LazyKind::Def | LazyKind::StrongDef if FILTER && self.lazy.definition_is_unused(meta) => None,
                LazyKind::StrongUndef | LazyKind::Common | LazyKind::Def | LazyKind::StrongDef => {
                    self.lazy.entry(meta.h, meta.c, len())
                }
            };
            let symbol_is_strong_undef = kind == LazyKind::StrongUndef;
            // Neither claimed IR nor its embedded native payload can reopen
            // an archive already passed by GNU's original scan.
            if PLUGIN
                && symbol_is_strong_undef
                && slot
                    .is_some_and(|entry| self.lazy.order().common_backward(self.lazy.pick(entry, index).index(), index))
            {
                *slot = None;
            }
            if SHADOWS
                && symbol_is_strong_undef
                && slot.is_some_and(|entry| {
                    let reference = QueueEntry {
                        local: meta.flags & GsymMeta::LOCAL_REFERENCE != 0,
                        ..QueueEntry::picked(entry, self.lazy.pick(entry, index))
                    };
                    self.shadows.hides(&reference, index, self.lazy.order(), true)
                })
            {
                *slot = None;
            }
        }
    }
}

impl<'table> ResolvedMembers<'_, '_, 'table> {
    #[inline(always)]
    pub fn member(&self, index: usize) -> &[Option<EntryRef<'table>>] {
        match &self.on_demand {
            None => &self.published.unwrap_or(&self.entries)[self.starts[index]..self.starts[index + 1]],
            Some(on_demand) => match on_demand.cells[index].get() {
                Some(entries) => entries,
                None => on_demand.initialize(index),
            },
        }
    }
}
impl<'link, 'table> ResolvedMembers<'_, 'link, 'table> {
    /// `None` if members are resolved on demand.
    pub fn into_rows(self) -> Option<Rows<'table>> {
        self.is_eager().then_some(Rows { entries: self.entries, published: self.published })
    }
    /// Whether the same members of one link resolved to `rows`.
    pub fn same_rows(&self, par: &bald_par::Par, rows: &Rows<'table>) -> bool {
        let (mine, other) =
            (self.published.unwrap_or(&self.entries), rows.published.unwrap_or(rows.entries.as_slice()));
        self.is_eager() && mine.len() == other.len() && {
            const ROWS: usize = 1 << 14;
            par.chunks(mine, ROWS).zip(par.chunks(other, ROWS)).all(|(mine, other)| mine == other)
        }
    }
    /// Whether every member was resolved up front.
    pub fn is_eager(&self) -> bool {
        self.on_demand.is_none()
    }
    /// Publish eager rows for the link (`bald_resolve_name_keys`), resolved
    /// from `lazy_metadata` against a table of `key_bound`; on-demand ones are partial.
    pub fn publish(
        &mut self,
        storage: &'table LinkStorage,
        key_bound: usize,
        lazy_metadata: &[(&'link [GsymMeta], usize)],
    ) {
        if self.on_demand.is_some() || self.published.is_some() || lazy_metadata.len() + 1 != self.starts.len() {
            return;
        }
        let members: Vec<(usize, usize, usize)> = (lazy_metadata.iter().enumerate())
            .map(|(index, (metadata, _))| (metadata.as_ptr() as usize, self.starts[index], metadata.len()))
            .collect();
        let entries = std::mem::take(&mut self.entries);
        self.published = Some(bald_resolve_name_keys::publish_rows(storage, key_bound, entries, &members));
    }
}

impl<'table> OnDemand<'_, '_, 'table> {
    #[inline(never)]
    fn initialize(&self, index: usize) -> &[Option<EntryRef<'table>>] {
        self.cells[index].get_or_init(|| {
            let syms = self.syms[index];
            let mut slots = vec![None; syms.len()].into_boxed_slice();
            self.resolver.resolve(index, 0, syms, &mut slots);
            slots
        })
    }
}

pub fn resolve_lazy_members<'r, 'link, 'table, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    files: &[T],
    resolver: MemberResolver<'r, 'link, 'table>,
) -> ResolvedMembers<'r, 'link, 'table> {
    let total: usize = resolver.lazy_metadata.iter().map(|(metadata, _)| metadata.len()).sum();
    if EXTRACTION.eager_member_resolution(total) {
        resolve_eagerly(par, files, resolver)
    } else {
        resolve_on_demand(files, resolver)
    }
}

fn lazy_syms<'link, T: ExtractionInput<'link>>(file: &T) -> LazyRows<'link> {
    match file.extraction_view() {
        ExtractionView::Summary { syms, lazy: true, .. } => syms,
        ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => LazyRows::EMPTY,
    }
}

fn resolve_on_demand<'r, 'link, 'table, T: ExtractionInput<'link>>(
    files: &[T],
    resolver: MemberResolver<'r, 'link, 'table>,
) -> ResolvedMembers<'r, 'link, 'table> {
    ResolvedMembers {
        starts: Vec::new(),
        entries: Vec::new(),
        published: None,
        on_demand: Some(OnDemand {
            cells: (0..files.len()).map(|_| bald_par::Once::new()).collect(),
            syms: files.iter().map(lazy_syms).collect(),
            resolver,
        }),
    }
}

fn resolve_eagerly<'r, 'link, 'table, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    files: &[T],
    resolver: MemberResolver<'r, 'link, 'table>,
) -> ResolvedMembers<'r, 'link, 'table> {
    let mut starts = Vec::with_capacity(files.len() + 1);
    let mut total = 0usize;
    for &(metadata, _) in resolver.lazy_metadata {
        starts.push(total);
        total += metadata.len();
    }
    starts.push(total);
    // Each chunk's task clears its own slots before resolving them, rather
    // than a parallel pass of its own first: one thread faulting it all in
    // is slow, and a separate pass is another wait on the extraction path.
    let mut entries = Vec::new();
    // Bounded chunks: members with hundreds of thousands of rows finished alone.
    const ROWS: usize = 4096;
    let chunks: Vec<(usize, usize, usize)> = (resolver.lazy_metadata.iter().enumerate())
        .flat_map(|(index, &(metadata, _))| {
            chunk_lens(metadata.len(), ROWS).enumerate().map(move |(at, len)| (index, at * ROWS, len))
        })
        .collect();
    let lens = chunks.iter().map(|chunk| chunk.2);
    let Ok(_) = append(par, &mut entries, lens, |chunk, mut slots| {
        let (index, start, len) = chunks[chunk];
        slots.extend_with(len, None);
        let mut slots = slots.finish();
        resolver.resolve(index, start, lazy_syms(&files[index]), &mut slots);
        Ok::<_, std::convert::Infallible>((slots, ()))
    });
    ResolvedMembers { starts, entries, published: None, on_demand: None }
}

#[cfg(test)]
mod tests;
