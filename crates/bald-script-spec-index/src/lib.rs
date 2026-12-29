//! Input-spec candidates, preserving first-match order across exact and wildcard names.

use bald_script_file_match::index::FileIndex;
use bald_symbol_pattern::Pattern;
use rustc_hash::{FxHashMap, FxHasher};
use std::hash::Hasher as _;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SpecAt {
    pub ordinary: bool,
    pub priority: usize,
    pub cmd_index: u32,
    pub item_index: usize,
}

#[cfg(target_pointer_width = "64")]
const _: [(); 24] = [(); std::mem::size_of::<SpecAt>()];

#[derive(Clone, Debug, Default)]
pub struct SpecIndex {
    exact: Vec<(u64, SpecAt)>,
    buckets: FxHashMap<u16, Bucket>,
    always: Vec<SpecAt>,
}

/// The specs of a script: all, and for one with many rules that name files, those of a file.
#[derive(Clone, Debug, Default)]
pub struct ScriptIndex {
    pub all: SpecIndex,
    pub by_file: Option<ByFile>,
    pub commons: Option<Commons>,
}

/// The specs of a script that take common symbols.
#[derive(Clone, Debug)]
pub struct Commons {
    pub files: FileIndex<SpecAt>,
    /// Those that `files` does not hold.
    pub others: Vec<SpecAt>,
    /// In document order. Even one that names a file can take what no other takes.
    pub all: Vec<SpecAt>,
}

/// The specs of a script by the files they can take sections of.
#[derive(Clone, Debug)]
pub struct ByFile {
    pub files: FileIndex<SpecAt>,
    /// Those that `files` does not hold.
    pub others: SpecIndex,
}

/// From this many on, a hash lookup or binary search is cheaper than trying all.
const MANY: usize = 32;

#[derive(Clone, Debug)]
enum Bucket {
    Few(Vec<SpecAt>),
    Many(ByPrefix),
}

impl Bucket {
    fn new(mut specs: Vec<(&[u8], SpecAt)>) -> Self {
        specs.sort_unstable();
        specs.dedup();
        if specs.len() < MANY || specs[0].0 == specs[specs.len() - 1].0 {
            Self::few(specs.into_iter().map(|(_, at)| at))
        } else {
            Self::Many(ByPrefix::new(&specs))
        }
    }

    fn few(specs: impl Iterator<Item = SpecAt>) -> Self {
        let mut specs: Vec<_> = specs.collect();
        specs.sort_unstable();
        specs.dedup();
        Self::Few(specs)
    }

    fn specs(&self) -> &[SpecAt] {
        match self {
            Self::Few(specs) => specs,
            Self::Many(by) => &by.specs,
        }
    }
}

/// A literal prefix, and the index of the longest other one it begins with.
type Prefix = (Box<[u8]>, Option<u32>);

/// Specs by the literal text their patterns begin with.
#[derive(Clone, Debug)]
struct ByPrefix {
    /// Sorted.
    prefixes: Arc<[Prefix]>,
    /// Those of `prefixes[i]` are `specs[starts[i]..starts[i + 1]]`, in order.
    starts: Vec<u32>,
    specs: Vec<SpecAt>,
}

impl ByPrefix {
    fn new(sorted: &[(&[u8], SpecAt)]) -> Self {
        let mut prefixes: Vec<Prefix> = Vec::new();
        let mut starts = vec![0];
        for same in sorted.chunk_by(|a, b| a.0 == b.0) {
            let prefix = same[0].0;
            let mut parent = prefixes.len().checked_sub(1).map(|last| last as u32);
            while let Some(at) = parent
                && !prefix.starts_with(&prefixes[at as usize].0)
            {
                parent = prefixes[at as usize].1;
            }
            prefixes.push((prefix.into(), parent));
            starts.push(starts[starts.len() - 1] + same.len() as u32);
        }
        Self { prefixes: prefixes.into(), starts, specs: sorted.iter().map(|&(_, at)| at).collect() }
    }

    fn of(&self, prefix: usize) -> &[SpecAt] {
        &self.specs[self.starts[prefix] as usize..self.starts[prefix + 1] as usize]
    }

    /// The specs of every prefix of `name`: one list, and any others in `more`.
    #[inline(never)]
    fn lists<'a>(&'a self, name: &[u8], more: &mut Vec<&'a [SpecAt]>) -> &'a [SpecAt] {
        let mut first: &[SpecAt] = &[];
        // Every prefix of `name` is one of the last text up to `name` too.
        let mut next = self.prefixes.partition_point(|(prefix, _)| **prefix <= *name).checked_sub(1);
        while let Some(at) = next {
            let (prefix, parent) = &self.prefixes[at];
            if name.starts_with(prefix) {
                if !first.is_empty() {
                    more.push(first);
                }
                first = self.of(at);
            }
            next = parent.map(|parent| parent as usize);
        }
        first
    }

    fn narrowed(&self, mut keep: impl FnMut(SpecAt) -> bool) -> Bucket {
        let mut specs = Vec::new();
        let mut starts = vec![0];
        for prefix in 0..self.prefixes.len() {
            specs.extend(self.of(prefix).iter().copied().filter(|&at| keep(at)));
            starts.push(specs.len() as u32);
        }
        if specs.len() < MANY {
            return Bucket::few(specs.into_iter());
        }
        Bucket::Many(Self { prefixes: self.prefixes.clone(), starts, specs })
    }
}

fn hash(name: &[u8]) -> u64 {
    let mut h = FxHasher::default();
    h.write(name);
    h.finish()
}

fn bucket_key(name: &[u8]) -> Option<u16> {
    let head = name.strip_prefix(b".").unwrap_or(name);
    match (head.first(), head.get(1)) {
        (Some(&a), Some(&b)) => Some(((a as u16) << 8) | b as u16),
        _ => None,
    }
}

fn literal_prefix(pattern: &Pattern) -> &[u8] {
    if matches!(pattern, Pattern::Any | Pattern::Suffix(_)) {
        return &[];
    }
    let text = match pattern {
        Pattern::Raw(raw) => raw.bytes.as_slice(),
        Pattern::Exact(_)
        | Pattern::Prefix(_)
        | Pattern::Suffix(_)
        | Pattern::Any
        | Pattern::StarGlob(_)
        | Pattern::Glob(_)
        | Pattern::LlvmGlob(_) => pattern.text().as_bytes(),
    };
    let literal = text.iter().position(|b| matches!(b, b'*' | b'?' | b'[' | b'\\')).unwrap_or(text.len());
    &text[..literal]
}

/// Exact patterns may still be pending until the builder is consumed.
///
/// ```compile_fail,E0599
/// use bald_script_spec_index::SpecIndexBuilder;
/// SpecIndexBuilder::default().candidates(b".text");
/// ```
/// ```compile_fail,E0382
/// use bald_script_spec_index::SpecIndexBuilder;
/// let b = SpecIndexBuilder::default();
/// let ready = b.finish();
/// let again = b.finish();
/// ```
#[derive(Default)]
pub struct SpecIndexBuilder<'a> {
    /// Hash of the name, its literal prefix, spec.
    exact: Vec<(u64, &'a [u8], SpecAt)>,
    /// By [`bucket_key`], the literal prefix of a pattern and its spec.
    buckets: FxHashMap<u16, Vec<(&'a [u8], SpecAt)>>,
    always: Vec<SpecAt>,
}

fn long_key(prefix: &[u8]) -> Option<u16> {
    (prefix.len() >= 3).then(|| bucket_key(prefix)).flatten()
}

impl<'a> SpecIndexBuilder<'a> {
    pub fn add(&mut self, at: SpecAt, patterns: &'a [Pattern]) {
        for pattern in patterns {
            let prefix = literal_prefix(pattern);
            if let Pattern::Exact(name) = pattern {
                self.exact.push((hash(name.as_bytes()), prefix, at));
                continue;
            }
            match long_key(prefix) {
                Some(key) => self.buckets.entry(key).or_default().push((prefix, at)),
                None => self.always.push(at),
            }
        }
    }

    pub fn finish(mut self) -> SpecIndex {
        // A short prefix bucket is cheaper to scan than a hash lookup and binary search.
        let mut counts = FxHashMap::<Option<u16>, usize>::default();
        for &(_, prefix, _) in &self.exact {
            *counts.entry(long_key(prefix)).or_default() += 1;
        }
        let mut exact = Vec::new();
        for (hash, prefix, at) in self.exact {
            let key = long_key(prefix);
            if counts[&key] >= MANY {
                exact.push((hash, at));
            } else if let Some(key) = key {
                self.buckets.entry(key).or_default().push((prefix, at));
            } else {
                self.always.push(at);
            }
        }
        exact.sort_unstable();
        exact.dedup();
        self.always.sort_unstable();
        self.always.dedup();
        let buckets = self.buckets.into_iter().map(|(key, specs)| (key, Bucket::new(specs))).collect();
        SpecIndex { exact, buckets, always: self.always }
    }
}
impl SpecIndex {
    /// How many entries there are, from which a name's candidates come.
    pub fn entries(&self) -> usize {
        self.exact.len() + self.always.len() + self.buckets.values().map(|bucket| bucket.specs().len()).sum::<usize>()
    }

    /// The index without the specs that `keep` refuses.
    #[must_use]
    pub fn narrowed(&self, mut keep: impl FnMut(SpecAt) -> bool) -> Self {
        let mut narrow = |bucket: &Bucket| match bucket {
            Bucket::Few(specs) => Bucket::Few(specs.iter().copied().filter(|&at| keep(at)).collect()),
            Bucket::Many(by) => by.narrowed(&mut keep),
        };
        Self {
            buckets: self.buckets.iter().map(|(&key, bucket)| (key, narrow(bucket))).collect(),
            always: self.always.iter().copied().filter(|&at| keep(at)).collect(),
            exact: self.exact.iter().copied().filter(|&(_, at)| keep(at)).collect(),
        }
    }

    #[inline(never)]
    fn exact_candidates(&self, name: &[u8]) -> &[(u64, SpecAt)] {
        let key = hash(name);
        let start = self.exact.partition_point(|&(hash, _)| hash < key);
        let rest = &self.exact[start..];
        let count = if rest.first().is_none_or(|&(hash, _)| hash != key) {
            0
        } else if rest.get(1).is_none_or(|&(hash, _)| hash != key) {
            1
        } else if rest.last().is_some_and(|&(hash, _)| hash == key) {
            rest.len()
        } else {
            rest.partition_point(|&(hash, _)| hash == key)
        };
        &rest[..count]
    }

    #[inline(always)]
    pub fn candidates(&self, name: &[u8]) -> Candidates<'_> {
        let exact = if self.exact.is_empty() { &[][..] } else { self.exact_candidates(name) };
        let mut more = Vec::new();
        let bucket = match bucket_key(name).and_then(|key| self.buckets.get(&key)) {
            None => &[][..],
            Some(Bucket::Few(specs)) => specs,
            Some(Bucket::Many(by)) => by.lists(name, &mut more),
        };
        Candidates { exact, bucket, always: &self.always, more }
    }
}

pub struct Candidates<'a> {
    exact: &'a [(u64, SpecAt)],
    bucket: &'a [SpecAt],
    always: &'a [SpecAt],
    /// Other lists like `bucket`; almost always none.
    more: Vec<&'a [SpecAt]>,
}

impl Candidates<'_> {
    #[inline(never)]
    fn next_of_many(&mut self) -> Option<SpecAt> {
        let lists = || [self.bucket, self.always].into_iter().chain(self.more.iter().copied());
        let firsts = lists().filter_map(|list| list.first().copied());
        let next = firsts.chain(self.exact.first().map(|&(_, at)| at)).min()?;
        if self.exact.first().is_some_and(|&(_, at)| at == next) {
            self.exact = &self.exact[1..];
        }
        for list in [&mut self.bucket, &mut self.always].into_iter().chain(&mut self.more) {
            if list.first() == Some(&next) {
                *list = &list[1..];
            }
        }
        Some(next)
    }
}

impl Iterator for Candidates<'_> {
    type Item = SpecAt;

    #[inline]
    fn next(&mut self) -> Option<SpecAt> {
        if !self.more.is_empty() {
            return self.next_of_many();
        }
        if self.exact.is_empty() {
            let next = match (self.bucket.first(), self.always.first()) {
                (Some(a), Some(b)) => *a.min(b),
                (Some(at), None) | (None, Some(at)) => *at,
                (None, None) => return None,
            };
            if self.bucket.first() == Some(&next) {
                self.bucket = &self.bucket[1..];
            }
            if self.always.first() == Some(&next) {
                self.always = &self.always[1..];
            }
            return Some(next);
        }
        let a = self.exact.first().map(|&(_, at)| at);
        let b = self.bucket.first().copied();
        let c = self.always.first().copied();
        let next = match (a, b, c) {
            (None, None, None) => return None,
            (Some(at), None, None) | (None, Some(at), None) | (None, None, Some(at)) => at,
            (Some(a), Some(b), None) | (Some(a), None, Some(b)) | (None, Some(a), Some(b)) => a.min(b),
            (Some(a), Some(b), Some(c)) => a.min(b).min(c),
        };
        if a == Some(next) {
            self.exact = &self.exact[1..];
        }
        if b == Some(next) {
            self.bucket = &self.bucket[1..];
        }
        if c == Some(next) {
            self.always = &self.always[1..];
        }
        Some(next)
    }
}

/// The candidates of two indexes, each spec from only one of them, in order.
pub struct Merged<'a> {
    first: Candidates<'a>,
    second: Option<Second<'a>>,
}

struct Second<'a> {
    rest: Candidates<'a>,
    /// The next of each index.
    next: [Option<SpecAt>; 2],
}

impl<'a> Merged<'a> {
    #[inline]
    pub fn new(name: &[u8], first: &'a SpecIndex, second: Option<&'a SpecIndex>) -> Self {
        let mut first = first.candidates(name);
        let second = second.and_then(|second| {
            let mut rest = second.candidates(name);
            let at = rest.next()?;
            Some(Second { rest, next: [first.next(), Some(at)] })
        });
        Self { first, second }
    }
}

impl Iterator for Merged<'_> {
    type Item = SpecAt;

    #[inline]
    fn next(&mut self) -> Option<SpecAt> {
        let Some(Second { rest, next: [a, b] }) = &mut self.second else { return self.first.next() };
        if a.is_some() && (b.is_none() || *a < *b) {
            std::mem::replace(a, self.first.next())
        } else {
            std::mem::replace(b, rest.next())
        }
    }
}

/// A 64-bit filter over what a set of section patterns can match, from the
/// first bytes of each pattern's literal prefix: a section whose bit is
/// missing skips the whole scan.
#[inline]
pub fn name_bit(name: &[u8]) -> u64 {
    // Three bytes distinguish `.te`xt from `.ro`data from `.da`ta; fewer
    // would put every dotted name in one bucket. The product's top bits
    // depend on all three (FNV's did not: most names shared one of 3 bits).
    let mut key = [0; 8];
    let head = &name[..name.len().min(3)];
    key[..head.len()].copy_from_slice(head);
    1u64 << (u64::from_le_bytes(key).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 58)
}

/// The bit a pattern can match, or all of them when it starts with a
/// wildcard and could match anything.
#[inline]
pub fn pattern_bits(p: &Pattern) -> u64 {
    let prefix = literal_prefix(p);
    if prefix.len() < 3 {
        return u64::MAX;
    }
    name_bit(prefix)
}

#[cfg(test)]
mod tests {
    use super::{Bucket, SpecAt, SpecIndex, SpecIndexBuilder, bucket_key, hash, name_bit};
    use bald_symbol_pattern::Pattern;

    /// Scripts keep, discard and constrain a few kinds of sections, and ask
    /// about each of the many inputs that are none of them.
    #[test]
    fn names_of_most_inputs_have_bits_of_their_own() {
        let many = [".text.f", ".rodata.x", ".data.rel.ro", ".bss.y", ".debug_info"];
        let few = [
            ".init",
            ".fini",
            ".ctors",
            ".dtors",
            ".jcr",
            ".note.x",
            ".eh_frame",
            ".gnu.lto_",
            ".gnu_debuglink",
            ".gcc_except_table",
            ".exception_ranges",
            ".preinit_array",
            ".sframe",
            ".comment",
        ];
        for (at, name) in many.iter().enumerate() {
            let bit = name_bit(name.as_bytes());
            assert!(few.iter().all(|other| name_bit(other.as_bytes()) != bit), "{name}");
            assert!(many[..at].iter().all(|other| name_bit(other.as_bytes()) != bit), "{name}");
        }
    }

    #[test]
    fn exact_ranges_keep_all_hash_collisions_and_merge_in_document_order() {
        let at = |i| SpecAt { ordinary: true, priority: i, cmd_index: i as u32, item_index: 0 };
        for name in [b"".as_slice(), b"x", b".debug_case", b".\xffz"] {
            let key = hash(name);
            for count in [0, 1, 2, 3, 32, 4096] {
                for before in [0, 1, 256] {
                    for after in [0, 1, 256] {
                        let mut index = SpecIndex::default();
                        if let Some(lower) = key.checked_sub(1) {
                            index.exact.extend((0..before).map(|i| (lower, at(i))));
                        }
                        index.exact.extend((0..count).map(|i| (key, at(i * 3))));
                        if let Some(upper) = key.checked_add(1) {
                            index.exact.extend((0..after).map(|i| (upper, at(i))));
                        }
                        index.always = vec![at(1), at(5), at(9)];
                        let mut expected: Vec<_> =
                            index.exact.iter().filter(|&&(hash, _)| hash == key).map(|&(_, at)| at).collect();
                        expected.extend_from_slice(&index.always);
                        if let Some(bucket) = bucket_key(name) {
                            let candidates = vec![at(2), at(5), at(10)];
                            expected.extend_from_slice(&candidates);
                            index.buckets.insert(bucket, Bucket::Few(candidates));
                        }
                        expected.sort_unstable();
                        expected.dedup();
                        assert_eq!(
                            index.candidates(name).collect::<Vec<_>>(),
                            expected,
                            "count={count}, before={before}, after={after}, name={name:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn exact_and_wildcard_candidates_match_a_document_order_scan() {
        let mut patterns: Vec<Vec<Pattern>> = [
            vec![".debug_case*"],
            vec![".debug_case17", ".debug_case*"],
            vec!["*"],
            vec!["*17"],
            vec![".text", ".text.*"],
            vec!["x", "δ", ".debug_case[0-9]"],
            vec![".debug_*17"],
            vec!["\\.literal"],
        ]
        .into_iter()
        .map(|names| names.into_iter().map(Pattern::parse).collect())
        .collect();
        patterns.extend((0..64).map(|i| vec![Pattern::parse(&format!(".debug_case{i}"))]));
        let mut index = SpecIndexBuilder::default();
        for (cmd_index, patterns) in patterns.iter().enumerate() {
            index.add(
                SpecAt { ordinary: true, priority: cmd_index, cmd_index: cmd_index as u32, item_index: 0 },
                patterns,
            );
        }
        let index = index.finish();
        for name in [".debug_case17", ".debug_case7", ".text", ".text.hot", "x", "δ", ".literal", "unclaimed"] {
            let matches =
                |at: &SpecAt| patterns[at.cmd_index as usize].iter().any(|pattern| pattern.matches(name.as_bytes()));
            let naive: Vec<_> = (0..patterns.len())
                .map(|cmd_index| SpecAt {
                    ordinary: true,
                    priority: cmd_index,
                    cmd_index: cmd_index as u32,
                    item_index: 0,
                })
                .filter(matches)
                .collect();
            let indexed: Vec<_> = index.candidates(name.as_bytes()).filter(matches).collect();
            assert_eq!(indexed, naive, "{name}");
        }
    }

    /// Names that begin with one another, repeated patterns and exact names, in
    /// buckets on both sides of the size that indexes their prefixes.
    #[test]
    fn prefixes_of_a_large_bucket_find_what_a_scan_of_it_does() {
        let mut state = 1u64;
        let mut random = |below: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 33) as usize % below
        };
        for count in [5, 31, 32, 33, 60, 300] {
            for _ in 0..20 {
                let mut name = || (0..random(5)).map(|_| ["a", "b", ".", "ab"][random(4)]).collect::<String>();
                let names: Vec<_> = (0..200).map(|_| format!(".te{}", name())).collect();
                let patterns: Vec<Vec<Pattern>> = (0..count)
                    .map(|i| {
                        (0..=i % 3)
                            .map(|_| {
                                Pattern::parse(&format!(".te{}{}", name(), ["*", "", "*b", "?", "[ab]*", ".*"][i % 6]))
                            })
                            .collect()
                    })
                    .collect();
                let at = |i: usize| SpecAt {
                    ordinary: !i.is_multiple_of(7),
                    priority: i / 2,
                    cmd_index: i as u32,
                    item_index: 0,
                };
                let mut index = SpecIndexBuilder::default();
                patterns.iter().enumerate().for_each(|(i, patterns)| index.add(at(i), patterns));
                let index = index.finish();
                let odd = index.narrowed(|at| at.cmd_index % 2 == 1);
                for name in &names {
                    let matches =
                        |at: &SpecAt| patterns[at.cmd_index as usize].iter().any(|p| p.matches(name.as_bytes()));
                    let mut expected: Vec<_> = (0..count).map(at).filter(matches).collect();
                    expected.sort_unstable();
                    let found: Vec<_> = index.candidates(name.as_bytes()).filter(matches).collect();
                    assert_eq!(found, expected, "{name}");
                    expected.retain(|at| at.cmd_index % 2 == 1);
                    let found: Vec<_> = odd.candidates(name.as_bytes()).filter(matches).collect();
                    assert_eq!(found, expected, "{name}");
                }
            }
        }
    }
}
