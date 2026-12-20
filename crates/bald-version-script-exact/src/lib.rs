//! A version script's exact names, indexed to the node that owns each, and
//! the parse's decision of which words are exact names. A large script (a
//! Rust dylib lists every export) does both on several threads.
use bald_symbol_pattern::Pattern;
use bald_version_script_lex::Tok;
use hashbrown::HashTable;
use std::hash::BuildHasher;

/// An indexed pattern: where its name is spelled, and the first node to name
/// it, which owns it. The index stores no names; callers spell entries.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    pub node: u32,
    pub pattern: u32,
    pub owner: u32,
}

#[derive(Clone, Debug)]
pub struct ExactIndex {
    /// Shared by clones. A large script's names are split across shards by
    /// middle hash bits, built in parallel.
    shards: std::sync::Arc<[HashTable<Entry>]>,
    longest: usize,
}

impl Default for ExactIndex {
    fn default() -> Self {
        ExactIndex { shards: std::sync::Arc::new([HashTable::new()]), longest: 0 }
    }
}

/// Names (or tokens) before the work is worth several threads.
const PARALLEL_ITEMS: usize = 1 << 16;
const SHARDS: usize = 16;

fn hash(name: &[u8]) -> u64 {
    rustc_hash::FxBuildHasher.hash_one(name)
}

/// Middle hash bits, which hashbrown uses for neither its bucket index (low
/// bits) nor its control bytes (top bits).
fn shard(hash: u64, shards: usize) -> usize {
    (hash >> 32) as usize & (shards - 1)
}

/// Run `work(0..parts)` across at most sixteen scoped threads, the caller
/// taking the first share.
fn parallel(parts: usize, work: impl Fn(usize) + Sync) {
    let threads = bald_execution::parallelism().clamp(1, SHARDS).min(parts);
    std::thread::scope(|scope| {
        for thread in 1..threads {
            let work = &work;
            scope.spawn(move || (thread..parts).step_by(threads).for_each(work));
        }
        (0..parts).step_by(threads).for_each(&work);
    });
}

/// `fill(part, slice)` over `out` split into up to 16 parts, in parallel.
fn fill_parallel<T: Send>(out: &mut [T], fill: impl Fn(usize, &mut [T]) + Sync) {
    let chunk = out.len().div_ceil(SHARDS).max(1);
    let cells: Vec<bald_par::Mutex<&mut [T]>> = out.chunks_mut(chunk).map(bald_par::Mutex::new).collect();
    parallel(cells.len(), |part| {
        cells[part].with(|cell| fill(part * chunk, cell));
    });
}

impl ExactIndex {
    /// Index the exact patterns of `lists`, each a node and its patterns, in
    /// order; a name's first entry owns it. `spelling` recovers an entry's name.
    pub fn build<'a>(lists: &[(u32, &'a [Pattern])], spelling: impl Fn(&Entry) -> &'a [u8] + Sync) -> Self {
        let total: usize = lists.iter().map(|(_, patterns)| patterns.len()).sum();
        let shards = if total >= PARALLEL_ITEMS { SHARDS } else { 1 };
        // Each part hashes its share of the patterns into per-shard buckets,
        // in order; each shard then takes its buckets part by part, so the
        // first node still owns a repeated name.
        let part = total.div_ceil(SHARDS).max(1);
        type Buckets = (usize, Vec<Vec<(u64, u32, u32)>>);
        let mut buckets: Vec<Buckets> = (0..total.div_ceil(part)).map(|_| (0, Vec::new())).collect();
        let bucket = |start: usize, out: &mut [Buckets]| {
            for (offset, (longest, buckets)) in out.iter_mut().enumerate() {
                let (mut first, mut left) = ((start + offset) * part, part);
                *buckets = (0..shards).map(|_| Vec::with_capacity(part / shards + part / (4 * shards))).collect();
                for (list, (_, patterns)) in lists.iter().enumerate() {
                    let skip = first.min(patterns.len());
                    let (taken, rest) = ((patterns.len() - skip).min(left), first - skip);
                    for (index, pattern) in patterns.iter().enumerate().skip(skip).take(taken) {
                        let Some(name) = pattern.exact_name() else { continue };
                        let key = hash(name);
                        buckets[shard(key, shards)].push((key, list as u32, index as u32));
                        *longest = (*longest).max(name.len());
                    }
                    (first, left) = (rest, left - taken);
                }
            }
        };
        if shards == 1 {
            bucket(0, &mut buckets)
        } else {
            fill_parallel(&mut buckets, bucket)
        }
        let longest = buckets.iter().map(|(longest, _)| *longest).max().unwrap_or(0);
        let build_shard = |which: usize| {
            let mut table = HashTable::with_capacity(buckets.iter().map(|(_, lists)| lists[which].len()).sum());
            for &(key, list, pattern) in buckets.iter().flat_map(|(_, lists)| &lists[which]) {
                let node = lists[list as usize].0;
                let entry = Entry { node, pattern, owner: node };
                // Most names are new. Fetch their spelling only when a
                // bucket needs an equality check, and reuse that search for
                // insertion. The first occurrence keeps ownership.
                table
                    .entry(key, |other| spelling(other) == spelling(&entry), |entry| hash(spelling(entry)))
                    .or_insert(entry);
            }
            table
        };
        let mut tables: Vec<HashTable<Entry>> = (0..shards).map(|_| HashTable::new()).collect();
        let build = |start: usize, out: &mut [HashTable<Entry>]| {
            for (offset, table) in out.iter_mut().enumerate() {
                *table = build_shard(start + offset);
            }
        };
        if shards == 1 {
            build(0, &mut tables)
        } else {
            fill_parallel(&mut tables, build)
        }
        ExactIndex { shards: tables.into(), longest }
    }

    /// The node that owns `name`, if the index lists it.
    pub fn get<'a>(&self, name: &[u8], spelling: impl Fn(&Entry) -> &'a [u8]) -> Option<usize> {
        if name.len() > self.longest {
            return None;
        }
        let key = hash(name);
        let table = &self.shards[shard(key, self.shards.len())];
        let entry = table.find(key, |entry| spelling(entry) == name)?;
        Some(entry.owner as usize)
    }
}

impl ExactIndex {
    pub fn is_empty(&self) -> bool {
        self.shards.iter().all(HashTable::is_empty)
    }

    /// Follow the nodes after one is inserted at the front.
    pub fn shift_nodes(&mut self) {
        let mut shards = self.shards.to_vec();
        for entry in shards.iter_mut().flat_map(HashTable::iter_mut) {
            entry.node += 1;
            entry.owner += 1;
        }
        self.shards = shards.into();
    }
}

/// Classified words and their source tokens stay borrowed together.
/// The only mutations take a word, leaving empty bytes in its place.
pub struct ExactWords<'a> {
    tokens: &'a mut [Tok],
    flags: Option<Vec<bool>>,
    short_run_end: usize,
}

pub enum Word {
    Exact(bald_symbol_pattern::text::Name),
    Other(bald_symbol_pattern::text::Text),
}

impl<'a> ExactWords<'a> {
    pub fn new(tokens: &'a mut [Tok], lld: bool) -> Self {
        Self { flags: exact_flags(tokens, lld), tokens, short_run_end: 0 }
    }

    #[inline]
    pub fn get(&self, pos: usize) -> Option<&Tok> {
        self.tokens.get(pos)
    }

    #[inline]
    pub fn take_word(&mut self, pos: usize) -> Option<Word> {
        let Tok::Word(word) = self.tokens.get_mut(pos)? else { return None };
        let word = std::mem::take(word);
        Some(if self.flags.as_ref().is_some_and(|flags| flags[pos]) {
            // SAFETY: this token was checked as ASCII, or is now empty.
            Word::Exact(unsafe { bald_symbol_pattern::text::Name::from_utf8_unchecked(word) })
        } else {
            Word::Other(word)
        })
    }

    /// A long run of exact `name;` pairs at `pos`, and its length in tokens.
    #[inline]
    pub fn take_run(&mut self, pos: usize) -> Option<(Vec<Pattern>, usize)> {
        // Measure each short run once, rather than again from every word.
        if pos < self.short_run_end {
            return None;
        }
        let run = ExactRun::at(self, pos)?;
        let count = run.0.len();
        if count < EXACT_RUN {
            self.short_run_end = pos + 2 * count;
            return None;
        }
        Some((run.take(), 2 * count))
    }
}

fn exact_flags(toks: &[Tok], lld: bool) -> Option<Vec<bool>> {
    if toks.len() < PARALLEL_ITEMS {
        return None;
    }
    let mut flags = vec![false; toks.len()];
    fill_parallel(&mut flags, |start, out| {
        for (flag, tok) in out.iter_mut().zip(&toks[start..]) {
            *flag = matches!(tok, Tok::Word(word) if word.is_ascii() && Pattern::owned_is_exact(word, lld));
        }
    });
    Some(flags)
}

/// Word-and-semicolon pairs before the parse takes a run of them at once.
const EXACT_RUN: usize = 1 << 12;

/// Consecutive pairs of a classified ASCII name and a semicolon. Borrow
/// the exact pairs measured so extraction cannot switch token buffers.
struct ExactRun<'a>(&'a mut [[Tok; 2]]);

impl<'a> ExactRun<'a> {
    #[inline]
    fn at(words: &'a mut ExactWords<'_>, pos: usize) -> Option<Self> {
        let flags = words.flags.as_ref()?.get(pos..)?;
        let toks = words.tokens.get_mut(pos..)?;
        let mut end = 0;
        while end + 1 < toks.len() && flags[end] && toks[end + 1] == Tok::Semi {
            end += 2;
        }
        Some(Self(toks[..end].as_chunks_mut::<2>().0))
    }

    fn take(self) -> Vec<Pattern> {
        let toks = self.0;
        let take = |pair: &mut [Tok; 2]| {
            let Tok::Word(word) = &mut pair[0] else { unreachable!("an exact run alternates words and semicolons") };
            // SAFETY: `exact_flags` checked the word is ASCII, which is valid UTF-8.
            Pattern::Exact(unsafe { bald_symbol_pattern::text::Name::from_utf8_unchecked(std::mem::take(word)) })
        };
        let count = toks.len();
        if count < PARALLEL_ITEMS {
            return toks.iter_mut().map(take).collect();
        }
        let mut out: Vec<Pattern> = (0..count).map(|_| Pattern::Any).collect();
        let chunk = count.div_ceil(SHARDS);
        let cells: Vec<_> = out.chunks_mut(chunk).zip(toks.chunks_mut(chunk)).map(bald_par::Mutex::new).collect();
        parallel(cells.len(), |part| {
            cells[part].with(|(patterns, pairs)| {
                for (slot, pair) in patterns.iter_mut().zip(pairs.iter_mut()) {
                    *slot = take(pair);
                }
            });
        });
        out
    }
}

#[test]
fn exact_runs_are_bounded_by_the_original_word_pairs() {
    for (tokens, pairs, expected) in [
        (PARALLEL_ITEMS - 1, EXACT_RUN, false),
        (PARALLEL_ITEMS, EXACT_RUN - 1, false),
        (PARALLEL_ITEMS, EXACT_RUN, true),
        (PARALLEL_ITEMS + 1, EXACT_RUN + 1, true),
    ] {
        let mut input = Vec::with_capacity(tokens);
        for i in 0..pairs + 3 {
            input.push(Tok::Word(if i == pairs { "a*" } else { "symbol" }.into()));
            input.push(Tok::Semi);
        }
        input.resize_with(tokens, || Tok::Semi);
        let mut words = ExactWords::new(&mut input, false);
        let run = words.take_run(0);
        assert_eq!(run.is_some(), expected);
        if let Some((run, len)) = run {
            assert_eq!((run.len(), len), (pairs, 2 * pairs));
        }
        assert!(matches!(words.take_word(2*pairs),Some(Word::Other(w)) if w=="a*"));
        assert!(words.take_run(2 * pairs + 2).is_none());
        assert_eq!(matches!(words.take_word(2 * pairs + 2), Some(Word::Exact(_))), tokens >= PARALLEL_ITEMS);
    }
}

#[test]
fn parallel_run_stops_before_non_ascii_and_incomplete_pairs() {
    let mut input = Vec::new();
    for _ in 0..PARALLEL_ITEMS {
        input.extend([Tok::Word("name".into()), Tok::Semi]);
    }
    let end = input.len();
    input.extend([Tok::Word("é".into()), Tok::Semi, Tok::Word("tail".into())]);
    let mut words = ExactWords::new(&mut input, false);
    let (patterns, consumed) = words.take_run(0).unwrap();
    assert_eq!(consumed, end);
    assert_eq!(patterns.len(), PARALLEL_ITEMS);
    assert!(matches!(words.take_word(end), Some(Word::Other(word)) if word == "é"));
    assert!(words.take_run(end + 2).is_none());
    assert!(matches!(words.take_word(end + 2), Some(Word::Exact(_))));
}

#[test]
fn exact_duplicates_keep_the_first_node_across_parts() {
    for count in [1, PARALLEL_ITEMS] {
        let first = [Pattern::exact_bytes(b"common")];
        let mut later = vec![Pattern::exact_bytes(b"common"); count];
        later.push(Pattern::exact_bytes(b"later"));
        let lists = [(0, first.as_slice()), (1, later.as_slice())];
        let spelling = |entry: &Entry| lists[entry.node as usize].1[entry.pattern as usize].exact_name().unwrap();
        let index = ExactIndex::build(&lists, spelling);
        assert_eq!(index.get(b"common", spelling), Some(0));
        assert_eq!(index.get(b"later", spelling), Some(1));
        assert_eq!(index.get(b"absent", spelling), None);
    }
}
