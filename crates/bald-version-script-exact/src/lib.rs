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

include!("index.rs");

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
        let flags = self.flags.as_ref()?;
        // Measure each short run once, rather than again from every word.
        if pos < self.short_run_end {
            return None;
        }
        let len = exact_run_len(self.tokens.get(pos..)?, &flags[pos..]);
        if len / 2 < EXACT_RUN {
            self.short_run_end = pos + len;
            return None;
        }
        Some((take_exact_run(&mut self.tokens[pos..pos + len]), len))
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

/// Length in tokens of the run of `word ;` pairs at the start of `toks`
/// whose words `exact` marks as exact names.
fn exact_run_len(toks: &[Tok], exact: &[bool]) -> usize {
    let mut end = 0;
    while end + 1 < toks.len() && exact[end] && toks[end + 1] == Tok::Semi {
        end += 2;
    }
    end
}

/// The patterns of a run [`exact_run_len`] measured, taking each word's
/// bytes; a long run converts on several threads.
fn take_exact_run(toks: &mut [Tok]) -> Vec<Pattern> {
    let take = |pair: &mut [Tok]| {
        let Tok::Word(word) = &mut pair[0] else { unreachable!("an exact run alternates words and semicolons") };
        // SAFETY: `exact_flags` checked the word is ASCII, which is valid UTF-8.
        Pattern::Exact(unsafe { bald_symbol_pattern::text::Name::from_utf8_unchecked(std::mem::take(word)) })
    };
    let count = toks.len() / 2;
    if count < PARALLEL_ITEMS {
        return toks.chunks_mut(2).map(take).collect();
    }
    let mut out: Vec<Pattern> = (0..count).map(|_| Pattern::Any).collect();
    let chunk = count.div_ceil(SHARDS);
    let cells: Vec<bald_par::Mutex<(&mut [Pattern], &mut [Tok])>> =
        out.chunks_mut(chunk).zip(toks.chunks_mut(2 * chunk)).map(bald_par::Mutex::new).collect();
    parallel(cells.len(), |part| {
        cells[part].with(|(patterns, pairs)| {
            for (slot, pair) in patterns.iter_mut().zip(pairs.chunks_mut(2)) {
                *slot = take(pair);
            }
        });
    });
    out
}

#[cfg(kani)]
mod proofs;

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
