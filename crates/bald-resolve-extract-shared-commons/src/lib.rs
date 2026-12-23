//! Initialized shared data can displace only globally visible COMMONs.
mod history;
use bald_input_name::NameHashKeys;
use bald_input_origin::archive_member_is_excluded;
use bald_input_types::{GsymMeta, LazySym};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_lazy_table::{EntryRef, LazyTable};
use bald_resolve_scan_order::{ScanOrder, Visit};
use rustc_hash::{FxHashMap, FxHashSet};
#[derive(Clone, Copy, PartialEq, Eq)]
struct Provider {
    file: usize,
    conditional: bool,
    /// The pass of its group that keeps a conditional one, if known; or 0.
    pass: u32,
}
impl Provider {
    fn read(&self, order: &ScanOrder) -> Visit {
        match self.pass {
            0 => order.read(self.file),
            pass => order.read(self.file).with_group_pass(pass),
        }
    }
}
#[derive(Default)]
pub struct Commons {
    history: history::History,
    definitions: FxHashMap<usize, Provider>,
    extra: FxHashMap<usize, Vec<Provider>>,
    local: FxHashSet<usize>,
    excluded: FxHashSet<usize>,
}
impl Commons {
    /// Whether the shared providers are `other`'s, for the names in `commons`
    /// if given: a walk asks about no other.
    pub fn same_providers(&self, other: &Self, commons: Option<&FxHashSet<usize>>) -> bool {
        match commons {
            Some(commons) => commons.iter().all(|key| {
                self.definitions.get(key) == other.definitions.get(key) && self.extra.get(key) == other.extra.get(key)
            }),
            None => self.definitions == other.definitions && self.extra == other.extra,
        }
    }
    /// Date the libraries that a later pass of their group is known to keep
    /// to it, `passes` giving each input's.
    pub fn date(&mut self, passes: &[Option<u32>]) {
        for provider in self.definitions.values_mut().chain(self.extra.values_mut().flatten()) {
            if provider.conditional {
                provider.pass = passes.get(provider.file).copied().flatten().unwrap_or(0);
            }
        }
    }
    pub fn define(&mut self, key: usize, file: usize, conditional: bool) {
        let provider = Provider { file, conditional, pass: 0 };
        match self.definitions.entry(key) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(provider);
            }
            std::collections::hash_map::Entry::Occupied(_) => {
                self.extra.entry(key).or_default().push(provider);
            }
        }
    }
    pub fn configure<'link, T: ExtractionInput<'link>>(
        &mut self,
        keys: &NameHashKeys,
        files: &[T],
        lazy: &LazyTable,
        excluded: &[String],
    ) {
        if self.definitions.is_empty() {
            return;
        }
        self.history.seed(keys, files, lazy, &self.definitions);
        for (index, file) in files.iter().enumerate() {
            match file.extraction_view() {
                ExtractionView::Object(object) => {
                    let excluded =
                        archive_member_is_excluded(object.name, object.origin.archive_name_len(), excluded, false);
                    for symbol in &object.symbols[object.first_global..] {
                        if excluded
                            && !symbol.is_undef()
                            && let Some(entry) = lazy.entry_by_name(keys, object.sym_name(symbol))
                        {
                            self.local.insert(entry.key());
                        }
                    }
                }
                ExtractionView::Summary { name, syms, meta, lazy: member, .. } => {
                    let is_excluded = archive_member_is_excluded(name, file.archive_name_len(), excluded, false);
                    if is_excluded {
                        self.excluded.insert(index);
                    }
                    if !member {
                        for (symbol, metadata) in syms.iter().zip(meta) {
                            if is_excluded
                                && matches!(symbol, LazySym::Common(_) | LazySym::Def(_) | LazySym::StrongDef(_))
                                && let Some(entry) = lazy.entry(metadata.h, metadata.c, metadata.len as usize)
                            {
                                self.local.insert(entry.key());
                            }
                        }
                    }
                }
                ExtractionView::Dso(_) => {}
            }
        }
    }
    #[inline(always)]
    pub fn selected(
        &mut self,
        (file, visit): (usize, Visit),
        symbols: &[LazySym<'_>],
        metadata: &[GsymMeta],
        entries: &[Option<EntryRef<'_>>],
    ) {
        if self.definitions.is_empty() {
            return;
        }
        self.history.selected((file, visit), symbols, metadata, entries);
        self.selected_visible(file, symbols, entries);
    }
    #[inline(never)]
    fn selected_visible(&mut self, file: usize, symbols: &[LazySym<'_>], entries: &[Option<EntryRef<'_>>]) {
        let excluded = self.excluded.contains(&file);
        for (symbol, entry) in symbols.iter().zip(entries) {
            if excluded
                && matches!(symbol, LazySym::Common(_) | LazySym::Def(_) | LazySym::StrongDef(_))
                && let Some(entry) = entry
            {
                self.local.insert(entry.key());
            }
        }
    }
    /// A local reference reopens a name whose COMMON was displaced by a DSO.
    pub fn reopened(&self, order: &ScanOrder, key: usize, visit: Visit) -> bool {
        !self.local.contains(&key) && self.history.reopened(key, visit, order, &self.definitions, &self.extra)
    }
    pub fn blocks(&self, order: &ScanOrder, key: usize, member: usize, upgrade: usize, from: Visit) -> bool {
        if self.definitions.is_empty() {
            return false;
        }
        let next = order.next_visit(upgrade, from.max(order.read(member)));
        let eligible = |provider: &Provider| {
            if provider.pass != 0 && provider.read(order) < next {
                return !self.local.contains(&key);
            }
            !self.local.contains(&key)
                && (!provider.conditional || provider.file > member && !order.backward(provider.file, member))
                && (provider.file < member || order.key(provider.file, member) < order.key(upgrade, member))
        };
        if let Some(bound) = self.history.bound(key, next, eligible, (order, &self.definitions, &self.extra)) {
            return bound;
        }
        self.definitions.get(&key).is_some_and(eligible)
            || self.extra.get(&key).is_some_and(|providers| providers.iter().any(eligible))
    }
    #[inline(always)]
    pub fn before(&self, order: &ScanOrder, key: usize, visit: Visit) -> bool {
        !self.definitions.is_empty() && self.before_populated(order, key, visit)
    }
    #[inline(never)]
    fn before_populated(&self, order: &ScanOrder, key: usize, visit: Visit) -> bool {
        let eligible = |provider: &Provider| !self.local.contains(&key) && provider.read(order) <= visit;
        if let Some(bound) = self.history.bound(key, visit, eligible, (order, &self.definitions, &self.extra)) {
            return bound;
        }
        self.definitions.get(&key).is_some_and(eligible)
            || self.extra.get(&key).is_some_and(|providers| providers.iter().any(eligible))
    }
}
