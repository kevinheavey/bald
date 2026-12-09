//! The link's by-name index of globals. Names the archive-name table holds
//! are found through it: a name's table key and the keys that occur give
//! its global. Every other name, and each one the linker adds later, sits
//! in a hash map of its shard.

#[repr(C)]
pub struct ShardEntry {
    confirm: u64,
    name_len: u32,
    global_index: u32,
}

impl ShardEntry {
    #[inline(always)]
    pub const fn new(confirm: u64, name_len: u32, global_index: u32) -> Self {
        Self { confirm, name_len, global_index }
    }

    #[inline(always)]
    pub fn matches(&self, confirm: u64, name_len: usize) -> bool {
        self.confirm == confirm && self.name_len as usize == name_len
    }

    #[inline(always)]
    pub const fn global_index(&self) -> u32 {
        self.global_index
    }

    #[inline(always)]
    pub const fn table_hash(&self) -> u64 {
        self.confirm
    }

    #[inline(always)]
    pub fn rebase(&mut self, base: u32) {
        self.global_index += base;
    }

    /// Name this entry's global `global_index`.
    #[inline(always)]
    pub fn set_global(&mut self, global_index: u32) {
        self.global_index = global_index;
    }
}

const _: [(); 16] = [(); std::mem::size_of::<ShardEntry>()];

pub type Shard = hashbrown::HashTable<ShardEntry, bald_input_storage::ArenaAlloc>;

/// Keys are numbered in words of this many: each word's keys belong to one
/// resolution shard.
pub const KEY_WORD: usize = 64;

/// A name table that gives each of its names a nonzero key.
pub trait KeyProbe: Sync {
    fn key(&self, hash: u64, confirm: u64, len: usize) -> Option<usize>;
}

/// The globals of a name table's keys: for each word of keys, the global
/// of its first key that occurs and which of its keys occur. A key's
/// global is its word's plus the count of keys before it that occur.
pub struct KeyedNames<'link> {
    probe: &'link dyn KeyProbe,
    numbering: Numbering,
}

/// How a key's global is found.
enum Numbering {
    /// Per 64-key word: the global of its first occurring key, and which
    /// keys occur (globals in key order).
    Words { word_globals: Vec<u32>, word_bits: Vec<u64> },
    /// Each key's global (key less one), `u32::MAX` for none.
    Ids(Vec<u32>),
}

impl<'link> KeyedNames<'link> {
    pub fn new(probe: &'link dyn KeyProbe, word_globals: Vec<u32>, word_bits: Vec<u64>) -> Self {
        assert_eq!(word_globals.len(), word_bits.len());
        Self { probe, numbering: Numbering::Words { word_globals, word_bits } }
    }

    /// Names numbered in any order: `ids[key - 1]` is the global of `key`,
    /// `u32::MAX` where no global has that name.
    pub fn from_ids(probe: &'link dyn KeyProbe, ids: Vec<u32>) -> Self {
        Self { probe, numbering: Numbering::Ids(ids) }
    }

    /// The global of `key`, if a global has that name.
    #[inline]
    pub fn global_of_key(&self, key: usize) -> Option<u32> {
        let index = key.checked_sub(1)?;
        match &self.numbering {
            Numbering::Words { word_globals, word_bits } => {
                let word = index / KEY_WORD;
                let bits = *word_bits.get(word)?;
                let bit = 1u64 << (index % KEY_WORD);
                (bits & bit != 0).then(|| word_globals[word] + (bits & (bit - 1)).count_ones())
            }
            Numbering::Ids(ids) => ids.get(index).copied().filter(|&id| id != u32::MAX),
        }
    }

    #[inline]
    pub fn find(&self, hash: u64, confirm: u64, len: usize) -> Option<u32> {
        self.global_of_key(self.probe.key(hash, confirm, len)?)
    }
}

/// Every global by name.
pub struct NameIndex<'link> {
    /// Per shard, the names without a key (every name, without `keyed`).
    pub maps: Vec<Shard>,
    pub keyed: Option<KeyedNames<'link>>,
}

impl<'link> NameIndex<'link> {
    pub fn new(maps: Vec<Shard>, keyed: Option<KeyedNames<'link>>) -> Self {
        Self { maps, keyed }
    }

    /// The global of the name whose route hash, confirm hash and length
    /// these are; `shard` is the route's shard.
    #[inline]
    pub fn find(&self, shard: usize, hash: u64, confirm: u64, len: usize) -> Option<u32> {
        if let Some(keyed) = &self.keyed
            && let Some(global) = keyed.find(hash, confirm, len)
        {
            return Some(global);
        }
        self.maps[shard].find(confirm, |entry| entry.matches(confirm, len)).map(ShardEntry::global_index)
    }

    /// Give a name no global has yet the global `global` (`find` first).
    pub fn insert_new(&mut self, shard: usize, confirm: u64, len: usize, global: u32) {
        let entry = ShardEntry::new(confirm, len as u32, global);
        self.maps[shard].insert_unique(confirm, entry, ShardEntry::table_hash);
    }

    /// Forget the map name of global `global`, if it has one there.
    pub fn remove_mapped(&mut self, shard: usize, confirm: u64, global: u32) {
        if let Ok(entry) = self.maps[shard].find_entry(confirm, |entry| entry.global_index() == global) {
            entry.remove();
        }
    }
}
