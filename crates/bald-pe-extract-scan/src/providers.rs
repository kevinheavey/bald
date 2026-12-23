//! GNU provider preference follows references forward through the input scan.
use anyhow::{Context, Result, ensure};
use bald_pe_extract_types::names::ArchiveNames;
use bald_pe_extract_types::{ArchiveSymbols, CachedArchive, ParsedCoff, ProviderRows};
use rustc_hash::FxHashMap;
use std::{cell::RefCell, path::PathBuf, sync::Arc};
type Member = (usize, u64);
/// Each name's providers beyond its first definer, in archive order.
pub type Candidates = bald_pe_extract_types::ProviderCandidates;

/// A one-based object load order. Zero is reserved for natural command order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoadOrder(std::num::NonZeroU32);
impl LoadOrder {
    #[inline]
    pub fn from_raw(order: u32) -> Option<Self> {
        std::num::NonZeroU32::new(order).map(Self)
    }

    #[inline]
    pub fn get(self) -> u32 {
        self.0.get()
    }

    fn append(events: &mut Vec<u64>, event: u64) -> Result<Self> {
        ensure!(events.len() < i32::MAX as usize, "PE load order exceeds 31 bits");
        let order = (events.len() + 1) as u32;
        events.push(event);
        Ok(Self(std::num::NonZeroU32::new(order).unwrap()))
    }

    fn event(self, events: &[u64]) -> Option<&u64> {
        events.get(self.0.get() as usize - 1)
    }
}

/// A load ordinal only identifies an event within this walk. Borrow the
/// restored directory for the whole sort or insertion search.
///
/// ```compile_fail,E0502
/// use bald_pe_extract_scan::providers::Providers;
/// fn replace(walk: &mut Providers, replacement: &mut Vec<u64>) {
///     let loads = walk.loads();
///     walk.restore_events(replacement);
///     let _ = loads.key(0, None);
/// }
/// ```
pub struct LoadEvents<'a> {
    ranks: &'a [usize],
    events: &'a [u64],
}

impl LoadEvents<'_> {
    #[inline]
    pub fn key(&self, slot: usize, arrival: Option<LoadOrder>) -> Option<(u64, u32)> {
        let event = match arrival {
            None => {
                let rank = *self.ranks.get(slot)?;
                ((rank as u64) << 32) | (slot - rank) as u64
            }
            Some(order) => *order.event(self.events)?,
        };
        Some((event, arrival.map_or(0, LoadOrder::get)))
    }

    fn arrival(&self, object: &ParsedCoff<'_>) -> Option<(u64, u32)> {
        self.key(object.origin.rank() as usize, LoadOrder::from_raw(object.origin.load_order()))
    }

    /// Keep a compact comparator key. Missing events sort last even when a
    /// valid event is u64::MAX because Origin only stores 31-bit ordinals.
    /// Checking the last key also covers the single-object case.
    pub fn order(&self, objects: &mut [ParsedCoff<'_>]) -> Result<()> {
        let key = |object: &ParsedCoff<'_>| self.arrival(object).unwrap_or((u64::MAX, u32::MAX));
        if !objects.is_sorted_by_key(key) {
            objects.sort_by_key(key);
        }
        if let Some(last) = objects.last() {
            self.arrival(last).context("missing PE load event")?;
        }
        Ok(())
    }

    pub fn insertion(&self, objects: &[ParsedCoff<'_>], object: &ParsedCoff<'_>) -> Option<usize> {
        let key = self.arrival(object)?;
        let mut valid = true;
        let at = objects.partition_point(|other| match self.arrival(other) {
            Some(other) => other <= key,
            None => {
                valid = false;
                false
            }
        });
        valid.then_some(at)
    }
}

pub struct Providers {
    candidates: Arc<Candidates>,
    auto_imports: FxHashMap<usize, usize>,
    references: RefCell<Vec<u64>>,
    ranks: Vec<usize>,
    group_ends: Option<Vec<usize>>,
    events: RefCell<Vec<u64>>,
    /// By archive slot, for `after_weak`.
    listings: RefCell<FxHashMap<usize, Listings>>,
}
/// Finds a name's entries in an archive index, sorting them by ID once
/// enough names were looked up.
#[derive(Default)]
struct Listings {
    lookups: u32,
    by_id: Vec<u32>,
}
impl Listings {
    fn positions(&mut self, ids: &[usize], id: usize) -> Vec<usize> {
        self.lookups = self.lookups.saturating_add(1);
        if self.lookups <= 8 || u32::try_from(ids.len()).is_err() {
            return (0..ids.len()).filter(|&at| ids[at] == id).collect();
        }
        if self.by_id.is_empty() {
            self.by_id = (0..ids.len() as u32).collect();
            self.by_id.sort_unstable_by_key(|&at| (ids[at as usize], at));
        }
        let start = self.by_id.partition_point(|&at| ids[at as usize] < id);
        let listed = self.by_id[start..].iter().map(|&at| at as usize);
        listed.take_while(|&at| ids[at] == id).collect()
    }
}
/// A finished walk's providers and references, kept to continue the walk.
pub struct State {
    candidates: Arc<Candidates>,
    auto_imports: FxHashMap<usize, usize>,
    references: Vec<u64>,
    ranks: Vec<usize>,
    group_ends: Option<Vec<usize>>,
}
impl Providers {
    pub fn into_state(self) -> State {
        let Self { candidates, auto_imports, references, ranks, group_ends, .. } = self;
        State { candidates, auto_imports, references: references.into_inner(), ranks, group_ends }
    }
    /// The walk `state` left, with no load events (see `restore_events`).
    pub fn from_state(state: State) -> Self {
        let State { candidates, auto_imports, references, ranks, group_ends } = state;
        let (references, events) = (RefCell::new(references), RefCell::default());
        Self { candidates, auto_imports, references, ranks, group_ends, events, listings: RefCell::default() }
    }
    /// Add input `slot`, the next, outside any group. Whether it was the next.
    pub fn add_input(&mut self, slot: usize) -> bool {
        if slot != self.ranks.len() {
            return false;
        }
        self.ranks.push(slot);
        if let Some(ends) = &mut self.group_ends {
            ends.push(slot);
        }
        true
    }
    /// The earliest reference to `id`, if any.
    pub fn referenced(&self, id: usize) -> Option<u64> {
        self.references.borrow().get(id).copied().filter(|&event| event != u64::MAX)
    }
    /// `cached`'s candidates when built from as many archives, else fresh
    /// ones stored there: a restart that adds only objects keeps them.
    /// Built from the entries indexing recorded (`ExtractionCache::provider_entries`),
    /// as [`Self::candidates`] builds them from the archives.
    pub fn cached_candidates(
        cached: &mut Option<(usize, Arc<Candidates>)>,
        archives: usize,
        (entries, last, repeats): &bald_pe_extract_types::ProviderEntries,
    ) -> Arc<Candidates> {
        match cached {
            Some((count, candidates)) if *count == archives => candidates.clone(),
            _ => {
                cached.insert((archives, Arc::new(Self::from_entries(entries, last.len(), repeats.clone())))).1.clone()
            }
        }
    }

    /// `entries` (ID, provider), in slot order, as candidates by ID.
    pub fn from_entries(entries: &[(usize, Member)], size: usize, repeats: FxHashMap<usize, Vec<usize>>) -> Candidates {
        Candidates::from_entries(entries, size, repeats)
    }
    /// `cached`'s auto-import aliases when built from as many `__imp_` names.
    pub fn cached_aliases<'c>(
        par: &bald_par::Par,
        cached: &'c mut Option<(usize, Vec<(usize, usize)>)>,
        names: &mut ArchiveNames<'_>,
        archives: &FxHashMap<usize, CachedArchive<'_>>,
    ) -> &'c [(usize, usize)] {
        let count = names.import_names().len();
        if cached.as_ref().is_none_or(|(built, _)| *built != count) {
            let aliases = bald_pe_extract_types::auto_import::aliases_paired(par, names, &pairs(names, archives));
            *cached = Some((names.import_names().len(), aliases));
        }
        &cached.as_ref().expect("just built").1
    }
    /// The providers of every archive's index names beyond each name's first
    /// definer. It depends only on the archives: a restart that adds an
    /// object, not an archive, can keep it.
    pub fn candidates(archives: &FxHashMap<usize, CachedArchive<'_>>, fallback: &[Option<Member>]) -> Candidates {
        let mut ordered: Vec<_> = archives.iter().collect();
        ordered.sort_unstable_by_key(|&(slot, _)| *slot);
        // A repeated library shares its first occurrence's index: it provides
        // what that does, at the same offsets, so lookups derive its entries.
        let (mut firsts, mut repeats) = (FxHashMap::default(), FxHashMap::<usize, Vec<usize>>::default());
        ordered.retain(|&(&slot, archive)| match firsts.entry(Arc::as_ptr(&archive.index)) {
            std::collections::hash_map::Entry::Occupied(first) => {
                repeats.entry(*first.get()).or_default().push(slot);
                false
            }
            std::collections::hash_map::Entry::Vacant(first) => {
                first.insert(slot);
                true
            }
        });
        // Counted by ID, then placed: a flat array, not a vector per name.
        let size =
            ordered.iter().flat_map(|(_, archive)| archive.index_ids.iter().map(|&id| id + 1)).max().unwrap_or(0);
        let (mut last, mut accepted) = (vec![usize::MAX; size], ProviderRows::new(size));
        for (&slot, archive) in ordered {
            for (&(_, offset), &id) in archive.index.iter().zip(archive.index_ids.iter()) {
                if last[id] == slot || fallback.get(id).copied().flatten().is_some_and(|m| m.0 == slot) {
                    continue;
                }
                last[id] = slot;
                accepted.push(id, (slot, offset));
            }
        }
        accepted.finish(repeats)
    }

    pub fn new(
        paths: &[PathBuf],
        groups: &FxHashMap<usize, u32>,
        candidates: Arc<Candidates>,
        names: &ArchiveNames<'_>,
        summaries: &[Arc<ArchiveSymbols>],
        slots: &[usize],
    ) -> Result<Self> {
        ensure!(paths.len() <= 0x3fff_ffff, "too many PE inputs for arrival-order metadata");
        let mut first = FxHashMap::default();
        let ranks: Vec<_> = paths
            .iter()
            .enumerate()
            .map(|(slot, _)| match groups.get(&slot).copied().unwrap_or(0) {
                0 => slot,
                group => *first.entry(group).or_insert(slot),
            })
            .collect();
        let group_ends = (!first.is_empty()).then(|| {
            let mut ends = vec![0; paths.len()];
            for (slot, &rank) in ranks.iter().enumerate() {
                ends[rank] = slot;
            }
            ends
        });
        let this = Self {
            candidates,
            auto_imports: FxHashMap::default(),
            references: RefCell::new(vec![u64::MAX; names.symbol_count()]),
            ranks,
            group_ends,
            events: RefCell::new(Vec::new()),
            listings: RefCell::default(),
        };
        for (symbols, &slot) in summaries.iter().zip(slots) {
            this.references(symbols, slot);
        }
        Ok(this)
    }
    /// `aliases`: `(public, __imp_ slot)` pairs, as `auto_import::aliases`.
    pub fn auto_imports(&mut self, aliases: &[(usize, usize)], fallback: &[Option<Member>]) {
        // A code-import member defines both spellings. Only distinct IAT
        // providers need the chronological alternative to a public provider.
        self.auto_imports = (aliases.iter().copied())
            .filter(|&(public, indirect)| {
                let direct = fallback.get(public).copied().flatten();
                direct.is_none() || direct != fallback.get(indirect).copied().flatten()
            })
            .collect();
    }
    fn references(&self, symbols: &ArchiveSymbols, slot: usize) {
        self.references_at(symbols, slot, self.event(slot));
    }
    pub fn references_at(&self, symbols: &ArchiveSymbols, _slot: usize, arrival: u64) {
        let mut references = self.references.borrow_mut();
        for &id in &symbols.undefined {
            if references.len() <= id {
                references.resize(id + 1, u64::MAX);
            }
            references[id] = references[id].min(arrival);
        }
    }
    pub fn reference(&self, id: usize) -> u64 {
        self.referenced(id).unwrap_or(0)
    }
    pub fn restore_events(&self, events: &mut Vec<u64>) {
        std::mem::swap(&mut *self.events.borrow_mut(), events);
    }
    pub fn loaded(&self, event: u64) -> Result<LoadOrder> {
        LoadOrder::append(&mut self.events.borrow_mut(), event)
    }

    /// This borrow excludes appends and restoring a different event directory.
    pub fn loads(&mut self) -> LoadEvents<'_> {
        LoadEvents { ranks: &self.ranks, events: self.events.get_mut() }
    }

    pub fn load_event(&self, slot: usize, arrival: Option<LoadOrder>) -> Result<u64> {
        let events = self.events.borrow();
        let loads = LoadEvents { ranks: &self.ranks, events: &events };
        let (event, _) = loads.key(slot, arrival).context("missing PE load event")?;
        Ok(event)
    }
}

impl Providers {
    pub fn reference_at(&self, id: usize, event: u64) {
        let mut references = self.references.borrow_mut();
        if references.len() <= id {
            references.resize(id + 1, u64::MAX);
        }
        references[id] = references[id].min(event);
    }
    pub fn event(&self, slot: usize) -> u64 {
        ((self.ranks[slot] as u64) << 32) | (slot - self.ranks[slot]) as u64
    }
    pub fn arrival(&self, id: usize, slot: usize) -> u64 {
        let reference = self.references.borrow().get(id).copied().unwrap_or(u64::MAX);
        let natural = self.event(slot);
        if reference == u64::MAX || reference <= natural {
            return natural;
        }
        let start = self.ranks[slot];
        let end = self.group_ends.as_ref().map_or(slot, |ends| ends[start]);
        if start == end {
            return u64::MAX;
        }
        let width = (end - start + 1) as u64;
        if reference >> 32 != start as u64 {
            return u64::MAX;
        }
        let pass = (reference as u32 as u64) / width;
        let candidate = ((start as u64) << 32) | (pass * width + (slot - start) as u64);
        if candidate < reference { candidate + width } else { candidate }
    }
    pub fn resolve(&self, id: usize, fallback: &[Option<Member>]) -> Option<Member> {
        let direct = self.resolve_provider(id, id, fallback);
        if self.auto_imports.is_empty() {
            return direct;
        }
        let Some(&indirect) = self.auto_imports.get(&id) else {
            return direct;
        };
        let imported = self.resolve_provider(id, indirect, fallback);
        match (direct, imported) {
            (Some(direct), Some(imported)) => {
                Some(if self.arrival(id, imported.0) < self.arrival(id, direct.0) { imported } else { direct })
            }
            (direct, imported) => direct.or(imported),
        }
    }

    /// An earlier IAT provider can be pulled without defining the bare
    /// symbol. Continue at the ordinary provider still ahead in the scan.
    pub fn direct_after_import(&self, id: usize, loaded: Member, fallback: &[Option<Member>]) -> Option<Member> {
        if self.auto_imports.is_empty() || !self.auto_imports.contains_key(&id) {
            return None;
        }
        let direct = self.resolve_provider(id, id, fallback)?;
        (self.arrival(id, loaded.0) < self.arrival(id, direct.0)).then_some(direct)
    }

    /// The provider of `id` after `loaded`, which left it undefined: a member
    /// that only defines it weakly does not end GNU ld's search. `None` if
    /// `loaded` was not found by this name.
    pub fn after_weak(
        &self,
        id: usize,
        loaded: Member,
        fallback: &[Option<Member>],
        archives: &FxHashMap<usize, CachedArchive<'_>>,
    ) -> Option<Member> {
        let archive = archives.get(&loaded.0)?;
        let mut listings = self.listings.borrow_mut();
        let listed = listings.entry(loaded.0).or_default().positions(&archive.index_ids, id);
        let mut listed = listed.into_iter().map(|at| archive.index[at].1).skip_while(|&offset| offset != loaded.1);
        listed.next()?;
        if let Some(offset) = listed.find(|&offset| offset != loaded.1) {
            return Some((loaded.0, offset));
        }
        let first = fallback.get(id).copied().flatten();
        let passed = (self.arrival(id, loaded.0), loaded.0);
        first
            .into_iter()
            .chain(self.candidates.providers(id, first))
            .map(|member| ((self.arrival(id, member.0), member.0), member))
            .filter(|&(at, _)| at > passed && at.0 != u64::MAX)
            .min()
            .map(|(_, member)| member)
    }

    /// Whether `loc` was found for the bare `id` only as its auto-import's
    /// `__imp_` provider, and that slot is defined already. GNU ld then
    /// imports through the slot it has: loading `loc` would define the slot
    /// again (another import library's, or a `--whole-archive` member's).
    pub fn import_satisfied(
        &self,
        id: usize,
        loc: Member,
        fallback: &[Option<Member>],
        defined: impl Fn(usize) -> bool,
    ) -> bool {
        if self.auto_imports.is_empty() {
            return false;
        }
        let Some(&indirect) = self.auto_imports.get(&id) else {
            return false;
        };
        defined(indirect)
            && self.resolve_provider(id, id, fallback) != Some(loc)
            && self.resolve_provider(id, indirect, fallback) == Some(loc)
    }

    fn resolve_provider(&self, reference: usize, provider: usize, fallback: &[Option<Member>]) -> Option<Member> {
        let first = fallback.get(provider).copied().flatten();
        if first.is_some_and(|member| self.arrival(reference, member.0) == self.event(member.0)) {
            return first;
        }
        first
            .into_iter()
            .chain(self.candidates.providers(provider, first))
            .filter_map(|member| {
                let event = self.arrival(reference, member.0);
                (event != u64::MAX).then_some((event, member))
            })
            .min_by_key(|&(event, member)| (event, member))
            .map(|(_, member)| member)
    }
}

/// Each `__imp_` ID's bare ID where a short import member lists the two
/// together (adjacent, at one offset), so the bare name needs no lookup.
fn pairs(names: &ArchiveNames<'_>, archives: &FxHashMap<usize, CachedArchive<'_>>) -> Vec<usize> {
    let (mut bare_of, mut read) = (vec![usize::MAX; names.symbol_count()], rustc_hash::FxHashSet::default());
    for CachedArchive { index, index_ids: ids, .. } in archives.values() {
        // A repeated library shares its first's index.
        if !index.first().is_none_or(|first| read.insert((first.0.as_ptr(), index.len()))) {
            continue;
        }
        for (at, &(name, offset)) in index.iter().enumerate() {
            let Some(public) = name.strip_prefix(b"__imp_").filter(|_| bare_of[ids[at]] == usize::MAX) else {
                continue;
            };
            let paired = |other: usize| index.get(other).is_some_and(|&entry| entry == (public, offset));
            if let Some(other) = [at.wrapping_sub(1), at + 1].into_iter().find(|&other| paired(other)) {
                bare_of[ids[at]] = ids[other];
            }
        }
    }
    bare_of
}

#[test]
fn load_order_requires_a_matching_restored_event() {
    let mut events = vec![];
    let order = LoadOrder::append(&mut events, 0).unwrap();
    assert_eq!(order.event(&[]), None);
    assert_eq!(order.event(&events), Some(&0));
    let next = LoadOrder::append(&mut events, u64::MAX).unwrap();
    assert_eq!(next.event(&events[..1]), None);
    assert_eq!(next.event(&events), Some(&u64::MAX));
}

#[cfg(test)]
mod tests {
    #[test]
    fn listings_are_the_same_sorted_or_not() {
        let ids: Vec<usize> = (0..200).map(|at| at * at % 37).collect();
        let mut listings = super::Listings::default();
        for id in (0..40).chain(0..40) {
            let expected: Vec<_> = (0..ids.len()).filter(|&at| ids[at] == id).collect();
            assert_eq!(listings.positions(&ids, id), expected);
        }
    }
}
