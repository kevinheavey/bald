//! The link's by-name index of globals. Names the archive-name table holds
//! are found through it: a name's table key and the keys that occur give
//! its global. Every other name, and each one the linker adds later, sits
//! in a hash map of its shard.

pub mod number;
pub mod scatter;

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
}

const _: [(); 16] = [(); std::mem::size_of::<ShardEntry>()];

/// The targets along a chain of `--defsym` aliases that starts at `name`.
/// Each alias has one row, which follows its target's unless they are in a
/// cycle, so that a chain costs one pass over the rows and not one for each
/// step. A cycle ends after a step for each row.
pub fn alias_targets<'link: 'rows, 'rows>(
    aliases: &'rows [(&'link [u8], &'link [u8])],
    mut name: &'rows [u8],
) -> impl Iterator<Item = &'link [u8]> {
    let mut row = aliases.len();
    std::iter::from_fn(move || {
        let (before, rest) = aliases.split_at(row);
        let named = |(alias, _): &(&[u8], &[u8])| *alias == name;
        let at = before.iter().rposition(named).or_else(|| Some(row + rest.iter().position(named)?))?;
        let target = aliases[at].1;
        (row, name) = (at, target);
        Some(target)
    })
    .take(aliases.len())
}

pub type Shard = hashbrown::HashTable<ShardEntry, bald_input_storage::ArenaAlloc>;

/// Keys are numbered in words of this many: each word's keys belong to one
/// resolution shard.
pub const KEY_WORD: usize = 64;

/// Borrow the complete words of a finished occurrence array. Archive
/// partitions start and end at word boundaries, so no byte is lost.
#[inline(always)]
pub fn key_words(seen: &[u8]) -> &[[[u8; 8]; 8]] {
    seen.as_chunks::<8>().0.as_chunks::<8>().0
}

// Compress eight 0/1 bytes to eight bits, the first lowest.
#[inline(always)]
fn pack_byte(chunk: [u8; 8]) -> u64 {
    u64::from_le_bytes(chunk).wrapping_mul(0x0102_0408_1020_4080) >> 56
}

#[inline(always)]
fn pack_word(word: &[[u8; 8]; 8]) -> u64 {
    let mut bits = 0;
    let mut byte = 0;
    while byte < 8 {
        bits |= pack_byte(word[byte]) << (byte * 8);
        byte += 1;
    }
    bits
}

/// Number the word range assigned to this shard in the shared array.
#[inline]
pub fn number_range(seen: &[[[u8; 8]; 8]], first: usize, bases: &mut [u32], bits: &mut [u64], count: u32) -> u32 {
    number_keys(&seen[first..first + bases.len()], bases, bits, count)
}

/// Number one shard's consecutive key words from its current count.
/// Each word has 64 presence bytes, grouped into eight little-endian chunks.
#[inline]
pub fn number_keys(seen: &[[[u8; 8]; 8]], bases: &mut [u32], bits: &mut [u64], mut count: u32) -> u32 {
    let mut word = 0;
    while word < seen.len() {
        let packed = pack_word(&seen[word]);
        bases[word] = count;
        bits[word] = packed;
        count += packed.count_ones();
        word += 1;
    }
    count
}

/// Convert the shard-local word bases to final global numbers.
#[inline]
pub fn rebase_keys(bases: &mut [u32], start: u32) {
    let mut i = 0;
    while i < bases.len() {
        bases[i] += start;
        i += 1;
    }
}

#[inline(always)]
fn key_position(key: usize) -> (usize, u64) {
    let index = key - 1;
    (index / KEY_WORD, 1u64 << (index % KEY_WORD))
}

#[inline(always)]
fn rank(first: u32, bits: u64, bit: u64) -> u32 {
    first + (bits & (bit - 1)).count_ones()
}

/// Resolve a nonzero key already recorded in the occurrence bitmap.
#[inline(always)]
pub fn global_of_known_key(word_globals: &[u32], word_bits: &[u64], key: usize) -> u32 {
    let (word, bit) = key_position(key);
    rank(word_globals[word], word_bits[word], bit)
}

#[inline]
fn lookup_key(word_globals: &[u32], word_bits: &[u64], key: usize) -> Option<u32> {
    if key == 0 {
        return None;
    }
    let (word, bit) = key_position(key);
    if word >= word_bits.len() || word_bits[word] & bit == 0 {
        return None;
    }
    Some(rank(word_globals[word], word_bits[word], bit))
}

/// A name table that gives each of its names a nonzero key.
pub trait KeyProbe: Sync {
    fn key(&self, hash: u64, confirm: u64, len: usize) -> Option<usize>;
}

/// The globals of a name table's keys: for each word of keys, the global
/// of its first key that occurs and which of its keys occur. A key's
/// global is its word's plus the count of keys before it that occur.
pub struct KeyedNames<'link> {
    probe: &'link dyn KeyProbe,
    word_globals: Vec<u32>,
    word_bits: Vec<u64>,
}

impl<'link> KeyedNames<'link> {
    pub fn new(probe: &'link dyn KeyProbe, word_globals: Vec<u32>, word_bits: Vec<u64>) -> Self {
        assert_eq!(word_globals.len(), word_bits.len());
        Self { probe, word_globals, word_bits }
    }

    /// The global of `key`, if a global has that name.
    #[inline]
    pub fn global_of_key(&self, key: usize) -> Option<u32> {
        lookup_key(&self.word_globals, &self.word_bits, key)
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

    /// Avoid hashing lengths absent from a small name index. Take the
    /// lengths from the index itself, including aliases. A key probe can
    /// find additional names, so always use the full lookup in that case.
    /// Lengths 64 bytes apart share a bit and still need the exact check.
    pub fn filter_lengths<'a, T: 'a>(
        &'a self,
        lookup: impl Fn(&[u8]) -> Option<T> + 'a,
    ) -> impl Fn(&[u8]) -> Option<T> + 'a {
        let mask = if self.keyed.is_none() && self.maps.iter().map(Shard::len).sum::<usize>() <= 1024 {
            self.maps.iter().flat_map(|map| map.iter()).fold(0u64, |mask, key| mask | 1u64.wrapping_shl(key.name_len))
        } else {
            u64::MAX
        };
        move |name| if mask & 1u64.wrapping_shl(name.len() as u32) != 0 { lookup(name) } else { None }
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
