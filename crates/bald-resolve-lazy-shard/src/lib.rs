//! One shard of the table of archive names: who defines each name.
use bald_input_types::{GsymMeta, LazyKind, LazyRows};
use bald_resolve_extract_types::{Route, RowDefinition};
use bald_resolve_lazy_buffers::NameOrdinal;
use bald_resolve_lazy_providers::{MemberIndex, Metadata, Provider};
use bald_resolve_scan_order::ScanOrder;
use hashbrown::{HashTable, hash_table::Entry};
use rustc_hash::FxHashMap;

/// The providers of each name that several archives have, by its hash and length.
pub type Providers = FxHashMap<(u64, u32), Vec<Provider>>;

/// A name of the table, and where its state and first providers are.
pub struct LazyEntry {
    pub confirm: u64,
    pub ordinal: NameOrdinal,
    pub name_len: u32,
}
impl LazyEntry {
    #[inline]
    pub fn matches(&self, confirm: u64, len: usize) -> bool {
        bald_resolve_types::same_name(self.confirm, self.name_len as usize, confirm, len)
    }
    #[inline]
    fn fresh(confirm: u64, name_len: u32, start: usize, used: &mut usize) -> Self {
        let ordinal = NameOrdinal::new(start + *used).expect("archive-name ordinal fits allocated slots");
        *used += 1;
        Self { confirm, ordinal, name_len }
    }
}
const _: [(); 24] = [(); std::mem::size_of::<LazyEntry>()];

/// A name that an archive member defines.
#[derive(Clone, Copy)]
pub struct Definition {
    pub confirm: u64,
    pub name_len: u32,
    pub member: MemberIndex,
    /// The first member of its archive.
    pub archive: usize,
    /// Whether it can take a COMMON symbol's place.
    pub real: bool,
}

/// Definers of a name after its first, by the name's key. The list is dropped
/// once it is longer than `limit`.
pub struct LaterDefiners {
    pub list: Option<Vec<(usize, usize)>>,
    pub limit: usize,
}
impl LaterDefiners {
    #[inline]
    fn note(&mut self, name: usize, member: usize) {
        if let Some(list) = &mut self.list {
            if list.len() < self.limit {
                list.push((name, member));
            } else {
                self.list = None;
            }
        }
    }
}

/// The shard while it is filled. Its slots start at `start` in the table's.
pub struct Shard {
    pub names: HashTable<LazyEntry>,
    pub providers: Providers,
    pub later: LaterDefiners,
    /// `foo@@V` definitions, (member, row, real): rare.
    pub versioned: Vec<(MemberIndex, usize, bool)>,
    pub start: usize,
    pub used: usize,
}
impl Shard {
    pub fn new(reserve: usize, start: usize, limit: usize) -> Self {
        Self {
            names: HashTable::with_capacity(reserve),
            providers: Providers::default(),
            later: LaterDefiners { list: Some(Vec::new()), limit },
            versioned: Vec::new(),
            start,
            used: 0,
        }
    }

    /// Add what a member defines, as routed to this shard. The members come
    /// in the order of the inputs.
    pub fn add_routes(&mut self, order: &ScanOrder, slots: &mut [Option<Metadata>], file: usize, records: &[Route]) {
        let member = MemberIndex::new(file).expect("archive member index out of range");
        let archive = order.archive_start(file);
        for record in records {
            let real = record.real();
            if record.versioned() {
                self.versioned.push((member, record.index(), real));
            }
            self.add(order, slots, Definition { confirm: record.confirm, name_len: record.len, member, archive, real });
        }
    }

    /// Add what a member defines to a table of one shard. `mark` sees every
    /// name's hash.
    pub fn add_rows(
        &mut self,
        order: &ScanOrder,
        slots: &mut [Option<Metadata>],
        file: usize,
        (syms, metadata): (LazyRows<'_>, &[GsymMeta]),
        mark: &impl Fn(u64),
    ) {
        let member = MemberIndex::new(file).expect("archive member index out of range");
        let archive = order.archive_start(file);
        let lld = order.is_lld();
        for row in 0..syms.len().min(metadata.len()) {
            let meta = &metadata[row];
            let Some(RowDefinition { real, versioned }) =
                RowDefinition::of(LazyKind::of(syms, metadata, row), meta.flags, lld)
            else {
                continue;
            };
            mark(meta.h);
            if versioned {
                self.versioned.push((member, row, real));
            }
            self.add(order, slots, Definition { confirm: meta.c, name_len: meta.len, member, archive, real });
        }
    }

    /// Add a definition. They come in the order of their members.
    #[inline]
    pub fn add(&mut self, order: &ScanOrder, slots: &mut [Option<Metadata>], new: Definition) {
        let Definition { confirm, name_len, member, archive, real } = new;
        match self.names.entry(
            confirm,
            |entry: &LazyEntry| entry.matches(confirm, name_len as usize),
            |entry| entry.confirm,
        ) {
            Entry::Occupied(mut occupied) => {
                let entry = occupied.get_mut();
                let Some(first) = &mut slots[entry.ordinal.index() - self.start] else {
                    unreachable!("a name of the shard has its first provider");
                };
                let again = first.any_member != member;
                if again {
                    self.later.note(entry.ordinal.key(), member.index());
                }
                if real && first.real_member.is_none() {
                    first.real_member = Some(member);
                }
                if entry.ordinal.multi() || first.any_member.index() < archive {
                    note_provider(order, &mut self.providers, entry, *first, member, real);
                } else {
                    entry.ordinal = entry.ordinal.with_flags(false, again);
                }
            }
            Entry::Vacant(vacant) => {
                slots[self.used] = Some(Metadata { any_member: member, real_member: real.then_some(member) });
                vacant.insert(LazyEntry::fresh(confirm, name_len, self.start, &mut self.used));
            }
        }
    }
}

/// The providers of names that several archives have, by the name's key.
pub type Lists = FxHashMap<usize, Box<[Provider]>>;

/// A shard's provider lists by the keys of its entries, which stay as they
/// are from here on.
pub fn lists(names: &HashTable<LazyEntry>, providers: Providers) -> Vec<(usize, Box<[Provider]>)> {
    let mut lists = Vec::with_capacity(providers.len());
    for ((confirm, name_len), list) in providers {
        if let Some(entry) = names.find(confirm, |entry| entry.matches(confirm, name_len as usize)) {
            lists.push((entry.ordinal.key(), list.into_boxed_slice()));
        }
    }
    lists
}

/// The lists of all shards, `count` in all. No two shards have a key in
/// common.
pub fn joined(shards: Vec<Vec<(usize, Box<[Provider]>)>>, count: usize) -> Lists {
    let mut joined = Lists::with_capacity_and_hasher(count, Default::default());
    for lists in shards {
        for (key, list) in lists {
            joined.insert(key, list);
        }
    }
    joined
}

/// Record a provider of `entry`'s name in another archive than the ones
/// before it, with the first archive's when it is the second.
#[cold]
#[inline(never)]
fn note_provider(
    order: &ScanOrder,
    providers: &mut Providers,
    entry: &mut LazyEntry,
    metadata: Metadata,
    member: MemberIndex,
    real: bool,
) {
    let list = providers
        .entry((entry.confirm, entry.name_len))
        .or_insert_with(|| vec![bald_resolve_lazy_providers::first(order, metadata)]);
    let duplicate = bald_resolve_lazy_providers::insert(order, list, member, real);
    entry.ordinal = entry.ordinal.with_flags(list.len() > 1, duplicate);
}
