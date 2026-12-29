//! A shared library's definitions, looked up through its `.gnu.hash` as the
//! runtime loader does, with the rules `SharedObject::defs` encodes: a base
//! name binds to the first visible strong definition, else the first visible
//! weak one, never a hidden (non-default) version; `base@version` names the
//! first definition of `base` with that version, hidden or not.
//!
//! Only a table that covers every definition the eager map would hold is
//! accepted: see [`Lookup::new`].

use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::Sym;
use bald_elf_types::{EM_SPARCV9, STB_LOCAL, STB_WEAK, VER_NDX_GLOBAL, VERSYM_HIDDEN};

/// A `.gnu.hash` section, whose bloom words are the file class's width.
#[derive(Clone, Copy)]
pub struct GnuHash<'a> {
    symoffset: u32,
    shift: u32,
    bloom: Bloom<'a>,
    buckets: &'a [u32],
    chains: &'a [u32],
}

/// Bloom filter words: ELFCLASS64's, or ELFCLASS32's, which a widened 32-bit
/// library keeps.
#[derive(Clone, Copy)]
enum Bloom<'a> {
    Wide(&'a [u64]),
    Narrow(&'a [u32]),
}

impl<'a> GnuHash<'a> {
    /// The table in `bytes`, for a `.dynsym` of `symbols` entries, with
    /// 4-byte bloom words when `elf32`; `None` when it is malformed,
    /// misaligned or does not cover the symbol table.
    pub fn parse(bytes: &'a [u8], symbols: usize, elf32: bool) -> Option<Self> {
        let word = |index: usize| -> Option<u32> { Le::read::<u32>(bytes, index * 4) };
        let (nbuckets, symoffset, bloom_size, shift) = (word(0)?, word(1)?, word(2)?, word(3)?);
        let bloom_start = 16;
        let bloom_end = bloom_start + usize::try_from(bloom_size).ok()?.checked_mul(if elf32 { 4 } else { 8 })?;
        let buckets_end = bloom_end + usize::try_from(nbuckets).ok()?.checked_mul(4)?;
        let chains_len = symbols.checked_sub(usize::try_from(symoffset).ok()?)?;
        let chains_end = buckets_end + chains_len.checked_mul(4)?;
        if nbuckets == 0 || bloom_size == 0 || shift >= 32 || chains_end > bytes.len() {
            return None;
        }
        Some(GnuHash {
            symoffset,
            shift,
            bloom: if elf32 {
                Bloom::Narrow(bytemuck::try_cast_slice(&bytes[bloom_start..bloom_end]).ok()?)
            } else {
                Bloom::Wide(bytemuck::try_cast_slice(&bytes[bloom_start..bloom_end]).ok()?)
            },
            buckets: bytemuck::try_cast_slice(&bytes[bloom_end..buckets_end]).ok()?,
            chains: bytemuck::try_cast_slice(&bytes[buckets_end..chains_end]).ok()?,
        })
    }

    /// Whether some chain is so long that walking it for each name would be
    /// slow: names that share a hash, or too few buckets. A map of every
    /// definition answers the same without the walks. A chain of more
    /// than 64 symbols has one at a multiple of 64 that does not end it.
    pub fn crowded(&self) -> bool {
        const LONG: usize = 64;
        let open = |&&value: &&u32| value & 1 == 0;
        (0..self.chains.len()).step_by(LONG).any(|at| {
            let (before, after) = self.chains.split_at(at);
            let after = after.iter().take_while(open).take(LONG).count();
            after != 0 && after + before.iter().rev().take_while(open).take(LONG).count() >= LONG
        })
    }

    /// The first symbol index the table covers.
    fn symoffset(&self) -> usize {
        self.symoffset as usize
    }

    /// Append the chain that starts at symbol `index`: each symbol behind its hash.
    #[inline]
    fn read_chain(&self, mut index: usize, chain: &mut Vec<(u32, usize)>) {
        let symoffset = self.symoffset();
        while let Some(&value) = self.chains.get(index - symoffset) {
            chain.push((value | 1, index));
            if value & 1 != 0 {
                break;
            }
            index += 1;
        }
    }

    /// Indices with the same hash, in order, after the Bloom test passed.
    #[inline(always)]
    fn bucket(&self, hash: u32) -> Candidates<'a> {
        let start = self.buckets[(hash % self.buckets.len() as u32) as usize];
        Candidates {
            chains: self.chains,
            symoffset: self.symoffset as usize,
            next: (start as usize >= self.symoffset as usize && start != 0).then_some(start as usize),
            hash,
        }
    }

    /// Whether the bloom filter has both bits of `hash`.
    #[inline]
    fn may_have(&self, hash: u32) -> bool {
        // GNU tables normally have a power of two words. The reader
        // also accepts other lengths, which still need the remainder.
        #[inline(always)]
        fn word_index(at: u32, len: usize) -> usize {
            if len.is_power_of_two() { at as usize & (len - 1) } else { at as usize % len }
        }
        match self.bloom {
            Bloom::Wide(bloom) => {
                let word = bloom[word_index(hash / 64, bloom.len())];
                let mask = (1u64 << (hash % 64)) | (1u64 << ((hash >> self.shift) % 64));
                word & mask == mask
            }
            Bloom::Narrow(bloom) => {
                let word = bloom[word_index(hash / 32, bloom.len())];
                let mask = (1u32 << (hash % 32)) | (1u32 << ((hash >> self.shift) % 32));
                word & mask == mask
            }
        }
    }
}

/// The rest of one bucket's chain, whose words hold hashes with the low bit
/// replaced by an end mark.
struct Candidates<'a> {
    chains: &'a [u32],
    symoffset: usize,
    next: Option<usize>,
    hash: u32,
}

impl Iterator for Candidates<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while let Some(index) = self.next {
            let value = *self.chains.get(index - self.symoffset)?;
            self.next = (value & 1 == 0).then_some(index + 1);
            if value | 1 == self.hash | 1 {
                return Some(index);
            }
        }
        None
    }
}

/// Whether this process still answers lookups through `.gnu.hash` tables: 0
/// trusts them, 1 distrusts them with a link still to retry, 2 distrusts them
/// after the retry began.
static TABLES: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

fn tables_trusted() -> bool {
    TABLES.load(std::sync::atomic::Ordering::Relaxed) == 0
}

/// A library's table missed a name its `.dynsym` defines (a name edited after
/// linking leaves a stale hash): later lookups in this process scan instead.
pub fn distrust_tables() {
    let _ = TABLES.compare_exchange(0, 1, std::sync::atomic::Ordering::Relaxed, std::sync::atomic::Ordering::Relaxed);
}

/// Run `link`, and once more if it failed after [`distrust_tables`]: the
/// retry scans each library's `.dynsym`, as GNU ld and LLD do.
pub fn retrying_without_tables<T, E>(mut link: impl FnMut() -> Result<T, E>) -> Result<T, E> {
    let result = link();
    let retry =
        || TABLES.compare_exchange(1, 2, std::sync::atomic::Ordering::Relaxed, std::sync::atomic::Ordering::Relaxed);
    if result.is_err() && retry().is_ok() { link() } else { result }
}

/// Lookups over one library's dynamic symbols.
#[derive(Clone, Copy)]
pub struct Lookup<'a> {
    syms: &'a [Sym],
    strtab: &'a [u8],
    versym: Option<&'a [u16]>,
    /// Version names by definition index (`.gnu.version_d`).
    versions: &'a [Option<&'a [u8]>],
    first_global: usize,
    sparc: bool,
    /// The table, when it covers every definition the eager map would hold.
    hash: Option<GnuHash<'a>>,
}

impl<'a> Lookup<'a> {
    /// The library's definitions, answerable by name ([`Lookup::find`]) when
    /// `hash` covers them all: no visible definition below `symoffset` (which
    /// the hash never reaches) and no `@` among the dynamic strings (a name the
    /// eager map would also index as `base@version`).
    pub fn new(
        syms: &'a [Sym],
        strtab: &'a [u8],
        versym: Option<&'a [u16]>,
        versions: &'a [Option<&'a [u8]>],
        first_global: usize,
        machine: u16,
        hash: Option<GnuHash<'a>>,
    ) -> Self {
        let mut lookup = Lookup { syms, strtab, versym, versions, first_global, sparc: machine == EM_SPARCV9, hash };
        lookup.hash = hash.filter(|hash| {
            tables_trusted()
                && !(0..hash.symoffset().min(syms.len())).any(|index| lookup.visible(index).is_some())
                && memchr::memchr(b'@', strtab).is_none()
        });
        lookup
    }

    /// Whether [`Lookup::find`] can answer.
    pub fn hashed(&self) -> bool {
        self.hash.is_some()
    }

    #[inline]
    fn eligible(&self, index: usize, sym: &Sym) -> bool {
        index >= self.first_global
            && !(self.sparc && sym.sym_type() == 13)
            && sym.binding() != STB_LOCAL
            && !matches!(sym.st_other & 3, 1 | 2)
            && !sym.is_undef()
    }

    /// Whether symbol `index` is named `name` and is a definition the eager
    /// map indexes; its versym entry if so. Compares in place, without
    /// measuring the name.
    #[inline]
    fn named(&self, index: usize, name: &[u8]) -> Option<u16> {
        let sym = self.syms.get(index)?;
        let start = sym.st_name as usize;
        let end = start.checked_add(name.len())?;
        if name.is_empty() || self.strtab.get(start..end)? != name || self.strtab.get(end) != Some(&0) {
            return None;
        }
        self.eligible(index, sym).then(|| self.versym(index))
    }

    /// The name of a definition the eager map indexes, with its versym entry.
    pub fn visible(&self, index: usize) -> Option<(&'a [u8], u16)> {
        let sym = self.syms.get(index)?;
        if index == 0 || !self.eligible(index, sym) {
            return None;
        }
        let rest = self.strtab.get(sym.st_name as usize..)?;
        let name = &rest[..memchr::memchr(0, rest).unwrap_or(rest.len())];
        (!name.is_empty()).then(|| (name, self.versym(index)))
    }

    /// Symbol `index`'s `.gnu.version` entry, hidden bit included; 0 without one.
    #[inline]
    pub fn versym(&self, index: usize) -> u16 {
        self.versym.and_then(|v| v.get(index).copied()).unwrap_or(0)
    }

    pub fn symbols(&self) -> &'a [Sym] {
        self.syms
    }

    /// The name of definition version `index`, if `.gnu.version_d` has one.
    pub fn version_name(&self, index: u16) -> Option<&'a [u8]> {
        self.versions.get(usize::from(index)).copied().flatten()
    }

    /// Whether no two definitions claim one key of the eager map: two visible
    /// non-hidden definitions of one name, or two of one name and version.
    /// Such a pair shares a hash, so only symbols of one bucket with equal
    /// hashes are compared. False without a covering table.
    pub fn distinct(&self) -> bool {
        let Some(hash) = self.hash else { return false };
        if self.no_pairs(hash) {
            return true;
        }
        let mut chain: Vec<(u32, usize)> = Vec::new();
        for &start in hash.buckets {
            if start == 0 || (start as usize) < hash.symoffset() {
                continue;
            }
            chain.clear();
            hash.read_chain(start as usize, &mut chain);
            if self.repeats(&chain) {
                return false;
            }
        }
        true
    }

    /// A pair of equal hashes in one bucket has equal high bits with
    /// no end marker between them. Check for these in a single pass
    /// over the words, before following any bucket pointers.
    fn no_pairs(&self, hash: GnuHash<'_>) -> bool {
        let mut seen: u64 = 0;
        for (at, &word) in hash.chains.iter().enumerate() {
            let bit = 1u64 << (word >> 26);
            if seen & bit != 0 && self.check_earlier(hash, at, word & !1) {
                return false;
            }
            seen = if word & 1 == 0 { seen | bit } else { 0 };
        }
        true
    }

    /// Only walk back a little way, since the table may even contain
    /// long unused chains. On doubt or a duplicate, let the bucket
    /// starts decide which symbols really belong to the same bucket.
    #[inline]
    fn check_earlier(&self, hash: GnuHash<'_>, at: usize, value: u32) -> bool {
        let mut before = at;
        while before != 0 {
            before -= 1;
            let prior = hash.chains[before];
            if prior & 1 != 0 {
                break;
            }
            if at - before > 16 {
                return true;
            }
            if prior == value && self.same_key(hash.symoffset() + before, hash.symoffset() + at) {
                return true;
            }
        }
        false
    }

    /// Whether two of these symbols, each behind its hash, claim one key.
    #[inline]
    fn repeats(&self, chain: &[(u32, usize)]) -> bool {
        for (at, &(value, first)) in chain.iter().enumerate() {
            for &(other, second) in &chain[at + 1..] {
                if other == value && self.same_key(first, second) {
                    return true;
                }
            }
        }
        false
    }

    /// Whether two symbols are visible definitions that claim one key.
    fn same_key(&self, first: usize, second: usize) -> bool {
        let Some((name, raw)) = self.visible(first) else { return false };
        let Some((other, raw_other)) = self.visible(second) else { return false };
        if name != other {
            return false;
        }
        if raw & VERSYM_HIDDEN == 0 && raw_other & VERSYM_HIDDEN == 0 {
            return true;
        }
        let (ndx, ndx_other) = (raw & !VERSYM_HIDDEN, raw_other & !VERSYM_HIDDEN);
        ndx > VER_NDX_GLOBAL
            && ndx_other > VER_NDX_GLOBAL
            && self.version_name(ndx).is_some()
            && self.version_name(ndx) == self.version_name(ndx_other)
    }

    /// The first strong definition of `name` among `candidates` with a
    /// default version, else the first weak one.
    #[inline]
    fn default_definition(&self, candidates: impl Iterator<Item = usize>, name: &[u8]) -> Option<usize> {
        let mut weak = None;
        for index in candidates {
            if self.named(index, name).is_some_and(|raw| raw & VERSYM_HIDDEN == 0) {
                if self.syms[index].binding() != STB_WEAK {
                    return Some(index);
                }
                if weak.is_none() {
                    weak = Some(index);
                }
            }
        }
        weak
    }

    // A covering table rules out a literal '@' in .dynstr. Split at
    // the first separator even when the version contains another one.
    #[inline]
    fn parts(name: &[u8]) -> (&[u8], Option<&[u8]>) {
        match memchr::memchr(b'@', name) {
            Some(at) => (&name[..at], Some(&name[at + 1..])),
            None => (name, None),
        }
    }

    /// Prepare a single name for repeated [`Self::find`] calls across libraries.
    pub fn query(name: &[u8]) -> impl Fn(&Self) -> Option<usize> {
        let (base, version) = Self::parts(name);
        let code = bald_elf_hash::gnu_hash(base);
        move |lookup| lookup.find_parts(base, version, code)
    }

    /// The symbol index `name` resolves to, as `SharedObject::defs` would;
    /// None as well without a covering table (see [`Lookup::hashed`]).
    pub fn find(&self, name: &[u8]) -> Option<usize> {
        self.find_hashed(name, bald_elf_hash::gnu_hash(name))
    }

    /// [`Lookup::find`] with `name`'s GNU hash already computed, for a caller
    /// that asks many libraries about one name.
    pub fn find_hashed(&self, name: &[u8], name_hash: u32) -> Option<usize> {
        let (base, version) = Self::parts(name);
        let code = if version.is_some() { bald_elf_hash::gnu_hash(base) } else { name_hash };
        self.find_parts(base, version, code)
    }

    #[inline(always)]
    fn find_parts(&self, base: &[u8], version: Option<&[u8]>, code: u32) -> Option<usize> {
        let hash = self.hash.as_ref()?;
        if !hash.may_have(code) {
            return None;
        }
        self.find_in_bucket(hash, base, version, code)
    }

    // Most libraries fail the Bloom test. Keep the chain walk and
    // version checks out of the loop asking each one about a name.
    #[inline(never)]
    fn find_in_bucket(&self, hash: &GnuHash<'_>, base: &[u8], version: Option<&[u8]>, code: u32) -> Option<usize> {
        let Some(version) = version else {
            return self.default_definition(hash.bucket(code), base);
        };
        hash.bucket(code).find(|&index| {
            self.named(index, base).is_some_and(|raw| {
                let ndx = raw & !VERSYM_HIDDEN;
                ndx > VER_NDX_GLOBAL && self.version_name(ndx) == Some(version)
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One bucket, `symoffset` 1 and one hashed symbol, with bloom words of
    /// `word` bytes.
    fn table(hash: u32, word: usize) -> Vec<u32> {
        let shift = 5;
        let bits = 8 * word as u32;
        let mut words = vec![1, 1, 1, shift];
        let mask = (1u64 << (hash % bits)) | (1u64 << ((hash >> shift) % bits));
        if word == 8 {
            words.extend([mask as u32, (mask >> 32) as u32]);
        } else {
            words.push(mask as u32);
        }
        words.extend([1, hash | 1]);
        words
    }

    #[test]
    fn duplicate_keys_stay_inside_their_bucket() {
        let null = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 };
        let a = Sym { st_name: 1, st_info: 0x10, st_shndx: 1, ..null };
        let b = Sym { st_name: 3, ..a };
        // One spelling occurs twice with other, potentially colliding names between.
        let syms = [null, null, a, b, Sym { st_info: STB_WEAK << 4, ..a }];
        let versions = [None, None, Some(b"V1".as_slice()), Some(b"V2"), Some(b"V1")];
        let check = |buckets: &[u32], chains: &[u32], last| {
            let hash = GnuHash { symoffset: 2, shift: 5, bloom: Bloom::Wide(&[0]), buckets, chains };
            let versym = [0, 0, 2, 1, last];
            let lookup = Lookup {
                syms: &syms,
                strtab: b"\0A\0B\0",
                versym: Some(&versym),
                versions: &versions,
                first_global: 2,
                sparc: false,
                hash: Some(hash),
            };
            (lookup.no_pairs(hash), lookup.distinct())
        };
        // Include the end word even after another hash intervenes.
        assert_eq!(check(&[2], &[100, 100, 101], 3), (false, false));
        assert_eq!(check(&[2], &[100, 1 << 31, 101], VERSYM_HIDDEN | 4), (false, false));
        // Equal hashes with different keys can still rule out duplicates.
        assert_eq!(check(&[2], &[100, 100, 101], VERSYM_HIDDEN | 3), (true, true));
        assert_eq!(check(&[2], &[100, 100, 103], 2), (true, true));
        assert_eq!(check(&[2, 4], &[100, 101, 101], 2), (true, true));
        assert_eq!(check(&[2, 3], &[101, 100, 101], 2), (true, true));
        // An apparent repeat might have no bucket that reaches both symbols.
        assert_eq!(check(&[0, 1, 5, u32::MAX], &[100, 100, 101], 2), (false, true));
        assert_eq!(check(&[3], &[100, 100, 100], 2), (false, true));
        assert_eq!(check(&[2], &[100, 100, 100], 2), (false, false));
    }

    #[test]
    fn distant_duplicates_still_need_the_bucket_start() {
        let a = Sym { st_name: 1, st_info: 0x10, st_other: 0, st_shndx: 1, st_value: 0, st_size: 0 };
        let b = Sym { st_name: 3, ..a };
        for gap in [15, 16, 17, 64] {
            let mut syms = vec![b; gap + 2];
            syms[1] = a;
            syms[1 + gap] = a;
            let mut words = vec![0; gap + 1];
            for (i, word) in words.iter_mut().enumerate() {
                *word = 2 * i as u32;
            }
            words[0] = u32::MAX - 1;
            words[gap] = u32::MAX;
            let distinct = |start| {
                let starts = [start];
                let hash =
                    GnuHash { symoffset: 1, shift: 5, bloom: Bloom::Wide(&[0]), buckets: &starts, chains: &words };
                Lookup::new(&syms, b"\0a\0b\0", None, &[], 1, 0, Some(hash)).distinct()
            };
            assert!(!distinct(1));
            assert!(distinct(2));
        }
    }

    #[test]
    fn elf32_tables_read_four_byte_bloom_words() {
        let hash = 0x1234_5677;
        for (elf32, word) in [(true, 4), (false, 8)] {
            let words = table(hash, word);
            let bytes: &[u8] = bytemuck::cast_slice(&words);
            let table = GnuHash::parse(bytes, 2, elf32).unwrap();
            assert!(table.may_have(hash));
            assert!(!table.may_have(hash ^ 1));
            assert_eq!(table.bucket(hash).collect::<Vec<_>>(), [1]);
            assert_eq!(table.bucket(hash ^ 0x8000_0000).count(), 0);
        }
        // Read at the wrong width, a 32-bit table does not cover the symbols.
        let words = table(hash, 4);
        assert!(GnuHash::parse(bytemuck::cast_slice(&words), 2, false).is_none());
    }

    #[test]
    fn bloom_positions_match_word_remainders() {
        for len in [1, 2, 3, 4, 7, 8, 17, 64] {
            for shift in [0, 5, 19, 31] {
                for hash in [0, 31, 32, 63, 64, 127, 253, 256, 3571, 0x9876_5432, u32::MAX] {
                    let mut wide = vec![0u64; len];
                    let mut narrow = vec![0u32; len];
                    wide[(hash / 64) as usize % len] = 1 << (hash % 64) | 1 << ((hash >> shift) % 64);
                    narrow[(hash / 32) as usize % len] = 1 << (hash % 32) | 1 << ((hash >> shift) % 32);
                    for bloom in [Bloom::Wide(&wide), Bloom::Narrow(&narrow)] {
                        let table = GnuHash { symoffset: 1, shift, bloom, buckets: &[1], chains: &[hash | 1] };
                        assert!(table.may_have(hash), "length {len}, hash {hash}, shift {shift}");
                        // The stored word has at most two bits. One of the
                        // other two first-bit positions must be absent.
                        assert!(!table.may_have(hash ^ 1) || !table.may_have(hash ^ 2));
                    }
                }
            }
        }
    }

    #[test]
    fn both_versioned_and_plain_queries_test_bloom_before_the_bucket() {
        let code = bald_elf_hash::gnu_hash(b"A");
        let null = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 };
        let sym = Sym { st_name: 1, st_info: 0x10, st_shndx: 1, ..null };
        let syms = [null, sym, sym];
        let versions = [None, None, Some(b"V1".as_slice()), Some(b"V2")];
        let chains = [code & !1, code | 1];
        for hit in [true, false] {
            let word = if hit { u64::MAX } else { 0 };
            let hash = GnuHash { symoffset: 1, shift: 5, bloom: Bloom::Wide(&[word]), buckets: &[1], chains: &chains };
            let lookup = Lookup {
                syms: &syms,
                strtab: b"\0A\0",
                versym: Some(&[0, VERSYM_HIDDEN | 2, 3]),
                versions: &versions,
                first_global: 1,
                sparc: false,
                hash: Some(hash),
            };
            assert_eq!(Lookup::query(b"A")(&lookup), hit.then_some(2));
            assert_eq!(lookup.find_hashed(b"A", code), hit.then_some(2));
            assert_eq!(lookup.find(b"A@V1"), hit.then_some(1));
            assert_eq!(lookup.find(b"A@V2"), hit.then_some(2));
            assert_eq!(lookup.find(b"A@V3"), None);
            assert_eq!(lookup.find_hashed(b"B", code), None);
        }
    }

    #[test]
    fn only_long_chains_are_crowded() {
        let crowded = |chains: &[u32]| {
            GnuHash { symoffset: 1, shift: 5, bloom: Bloom::Wide(&[0]), buckets: &[1], chains }.crowded()
        };
        assert!(!crowded(&[]));
        for start in 0..130 {
            for (length, long) in [(1, false), (63, false), (64, true), (65, true), (300, true)] {
                // `length` symbols before the one that ends the chain.
                let mut chains = vec![1; start];
                chains.resize(start + length, 2);
                assert_eq!(crowded(&chains), long, "{start} {length}");
                chains.extend([3; 70]);
                assert_eq!(crowded(&chains), long, "{start} {length}");
            }
        }
    }

    #[test]
    fn shifts_past_the_hash_width_are_refused() {
        let mut words = table(1, 4);
        words[3] = 40;
        assert!(GnuHash::parse(bytemuck::cast_slice(&words), 2, true).is_none());
    }
}
