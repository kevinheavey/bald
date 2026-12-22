//! The old symbol table as a patch keeps it: runs of its entries, copied
//! whole, between which the changed objects' entries go in. A patch drops a
//! few thousand of a large image's million symbols, so what it keeps is a
//! few runs, and only the entries that could be dropped are looked at one
//! by one.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_incr_ranges::Ranges;
use bald_macho_types::{N_EXT, N_PEXT, N_STAB, Nlist64};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::ops::Range;

const N_SO: u8 = 0x64;
/// Entries a thread takes at once.
const CHUNK: usize = 16 << 10;

/// The old image's symbol table, read in place.
#[derive(Clone, Copy)]
pub struct Symbols<'a>(&'a [[u8; 16]]);

impl<'a> Symbols<'a> {
    pub fn new(raw: &'a [u8]) -> Self {
        Self(raw.as_chunks().0)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Entry `index`, which must be one.
    pub fn at(&self, index: usize) -> Nlist64 {
        decode(&self.0[index])
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Nlist64> + 'a {
        self.0.iter().map(decode)
    }

    /// The indices in `within` whose entry `wanted` takes, in order.
    pub fn matching(
        &self,
        par: &bald_par::Par,
        within: Range<usize>,
        wanted: impl Fn(usize, &Nlist64) -> bool + Sync,
    ) -> Vec<usize> {
        let start = within.start;
        let found: Vec<Vec<usize>> = (par.chunks(&self.0[within], CHUNK).enumerate())
            .map(|(chunk, entries)| {
                (entries.iter().enumerate())
                    .map(|(at, entry)| (start + chunk * CHUNK + at, decode(entry)))
                    .filter(|(index, symbol)| wanted(*index, symbol))
                    .map(|(index, _)| index)
                    .collect()
            })
            .collect();
        found.concat()
    }

    /// The entries [`crate::Freed::stale`] could call stale, and those that
    /// open and close debug-map groups: every other one stays unless its
    /// group goes. `old` are the changed objects' old atoms, and `named`
    /// says whether a global is one of the names that go wherever they are;
    /// none are, without it.
    pub fn doubtful(
        &self,
        par: &bald_par::Par,
        within: Range<usize>,
        old: &Ranges,
        named: Option<&(dyn Fn(u32) -> bool + Sync)>,
    ) -> Vec<usize> {
        self.matching(par, within, |_, symbol| {
            if symbol.n_type & N_STAB != 0 {
                return symbol.n_type == N_SO;
            }
            old.contains(symbol.n_value)
                || symbol.n_value != 0 && old.contains(symbol.n_value - 1)
                || symbol.n_type & (N_EXT | N_PEXT) != 0 && named.is_some_and(|named| named(symbol.n_strx))
        })
    }
}

fn decode(bytes: &[u8; 16]) -> Nlist64 {
    Nlist64 {
        n_strx: Le::get_at::<u32>(bytes, 0),
        n_type: bytes[4],
        n_sect: bytes[5],
        n_desc: Le::get_at::<u16>(bytes, 6),
        n_value: Le::get_at::<u64>(bytes, 8),
    }
}

fn encode(entry: &mut [u8; 16], symbol: &Nlist64) {
    Le::put_at::<u32>(entry, 0, symbol.n_strx);
    (entry[4], entry[5]) = (symbol.n_type, symbol.n_sect);
    Le::put_at::<u16>(entry, 6, symbol.n_desc);
    Le::put_at::<u64>(entry, 8, symbol.n_value);
}

enum Run {
    /// Entries of the old table.
    Old(Range<usize>),
    New(Vec<Nlist64>),
}

impl Run {
    fn len(&self) -> usize {
        match self {
            Self::Old(range) => range.len(),
            Self::New(symbols) => symbols.len(),
        }
    }
}

/// One part of the new table (locals, external definitions), in order.
#[derive(Default)]
pub struct Part {
    runs: Vec<Run>,
    len: usize,
}

impl Part {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Append the old table's entries `range`.
    pub fn keep(&mut self, range: Range<usize>) {
        self.len += range.len();
        match self.runs.last_mut() {
            _ if range.is_empty() => {}
            Some(Run::Old(last)) if last.end == range.start => last.end = range.end,
            _ => self.runs.push(Run::Old(range)),
        }
    }

    /// Put `symbols` before entry `at`, or at the end.
    pub fn insert(&mut self, at: usize, symbols: Vec<Nlist64>) {
        if symbols.is_empty() {
            return;
        }
        self.len += symbols.len();
        let mut before = 0;
        for index in 0..self.runs.len() {
            if at == before {
                self.runs.insert(index, Run::New(symbols));
                return;
            }
            let len = self.runs[index].len();
            if at < before + len {
                let tail = match &mut self.runs[index] {
                    Run::Old(range) => {
                        let middle = range.start + (at - before);
                        Run::Old(middle..std::mem::replace(&mut range.end, middle))
                    }
                    Run::New(held) => Run::New(held.split_off(at - before)),
                };
                self.runs.splice(index + 1..index + 1, [Run::New(symbols), tail]);
                return;
            }
            before += len;
        }
        self.runs.push(Run::New(symbols));
    }

    /// Where the old table's entry `index` is now, if it stays.
    pub fn position(&self, index: usize) -> Option<usize> {
        let mut before = 0;
        for run in &self.runs {
            if let Run::Old(range) = run
                && range.contains(&index)
            {
                return Some(before + index - range.start);
            }
            before += run.len();
        }
        None
    }

    /// The new entries, each with its place.
    pub fn added(&self) -> impl Iterator<Item = (usize, &Nlist64)> {
        let mut before = 0;
        self.runs.iter().flat_map(move |run| {
            let start = before;
            before += run.len();
            let symbols = match run {
                Run::Old(_) => &[][..],
                Run::New(symbols) => symbols,
            };
            symbols.iter().enumerate().map(move |(at, symbol)| (start + at, symbol))
        })
    }

    /// The old table's entries that stay, as (their place now, their
    /// indices there), in order.
    pub fn kept(&self) -> impl Iterator<Item = (usize, Range<usize>)> + '_ {
        let mut before = 0;
        self.runs.iter().filter_map(move |run| {
            let start = before;
            before += run.len();
            match run {
                Run::Old(range) => Some((start, range.clone())),
                Run::New(_) => None,
            }
        })
    }

    pub fn iter<'s>(&'s self, old: Symbols<'s>) -> impl Iterator<Item = Nlist64> + 's {
        self.runs.iter().flat_map(move |run| {
            let (range, symbols) = match run {
                Run::Old(range) => (range.clone(), &[][..]),
                Run::New(symbols) => (0..0, symbols.as_slice()),
            };
            range.map(move |index| old.at(index)).chain(symbols.iter().copied())
        })
    }
}

/// The new table's bytes: `parts`, then `undefined`.
pub fn write(par: &bald_par::Par, old: Symbols<'_>, parts: [&Part; 2], undefined: &[Nlist64]) -> Vec<u8> {
    let total = parts.iter().map(|part| part.len).sum::<usize>() + undefined.len();
    let mut table = vec![0u8; total * 16];
    let mut rest = table.as_chunks_mut::<16>().0;
    let mut copies = Vec::new();
    for run in parts.into_iter().flat_map(|part| &part.runs) {
        let entries;
        (entries, rest) = rest.split_at_mut(run.len());
        match run {
            Run::Old(range) => {
                copies.extend(entries.chunks_mut(CHUNK).zip(old.0[range.clone()].chunks(CHUNK)));
            }
            Run::New(symbols) => entries.iter_mut().zip(symbols).for_each(|(entry, symbol)| encode(entry, symbol)),
        }
    }
    rest.iter_mut().zip(undefined).for_each(|(entry, symbol)| encode(entry, symbol));
    par.into_iter(copies).for_each(|(to, from): (&mut [[u8; 16]], &[[u8; 16]])| to.copy_from_slice(from));
    table
}

/// The NUL-terminated string at `at` of a string table's bytes.
pub fn string(table: &[u8], at: u32) -> Option<&[u8]> {
    let bytes = table.get(at as usize..)?;
    Some(std::ffi::CStr::from_bytes_until_nul(bytes).map_or(bytes, std::ffi::CStr::to_bytes))
}

/// Some names, for a scan of a string table that reads few strings whole:
/// whether the string at an offset is one of them.
pub struct Wanted<'a> {
    names: FxHashSet<&'a [u8]>,
    /// Which lengths the names have.
    lengths: Vec<usize>,
}

impl<'a> Wanted<'a> {
    pub fn new(names: impl IntoIterator<Item = &'a [u8]>) -> Self {
        let names: FxHashSet<&[u8]> = names.into_iter().collect();
        let mut lengths: Vec<usize> = names.iter().map(|name| name.len()).collect();
        lengths.sort_unstable();
        lengths.dedup();
        Self { names, lengths }
    }

    pub fn find<'t>(&self, table: &'t [u8], at: u32) -> Option<&'t [u8]> {
        let rest = table.get(at as usize..)?;
        // A string of one of those lengths ends there. Many lengths cost
        // more to try than the string does to read.
        if self.lengths.len() <= 8 && !self.lengths.iter().any(|&len| rest.get(len).is_none_or(|&byte| byte == 0)) {
            return None;
        }
        string(table, at).filter(|name| self.names.contains(name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn symbol(value: u64) -> Nlist64 {
        Nlist64 { n_strx: value as u32 + 1, n_type: 0xe, n_sect: 2, n_desc: 3, n_value: value }
    }

    fn table(count: u64) -> Vec<u8> {
        let mut bytes = vec![0; count as usize * 16];
        for (value, entry) in bytes.as_chunks_mut::<16>().0.iter_mut().enumerate() {
            encode(entry, &symbol(value as u64));
        }
        bytes
    }

    /// Every operation, against the plain vectors it stands for.
    #[test]
    fn parts_edit_as_vectors_do() {
        let raw = table(40);
        let old = Symbols::new(&raw);
        let mut seed = 7u64;
        let mut random = move |below: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize % below
        };
        for _ in 0..500 {
            let (mut part, mut plain) = (Part::default(), Vec::new());
            for index in 0..old.len() {
                if random(4) != 0 {
                    part.keep(index..index + 1);
                    plain.push(index as u64);
                }
            }
            for round in 0..3 {
                let new: Vec<u64> = (0..random(4) as u64).map(|at| 100 * (round + 1) + at).collect();
                let at = random(plain.len() + 1);
                part.insert(at, new.iter().map(|&value| symbol(value)).collect());
                plain.splice(at..at, new);
            }
            let values = |part: &Part| part.iter(old).map(|symbol| symbol.n_value).collect::<Vec<_>>();
            assert_eq!(values(&part), plain);
            assert_eq!(part.len(), plain.len());
            for index in 0..old.len() {
                assert_eq!(part.position(index), plain.iter().position(|&value| value == index as u64));
            }
            assert!(part.added().all(|(at, symbol)| plain[at] == symbol.n_value));
            assert_eq!(part.added().count(), plain.iter().filter(|&&value| value >= 100).count());
            assert!(part.kept().all(|(at, range)| range.enumerate().all(|(n, index)| plain[at + n] == index as u64)));
            let written = bald_test_support_par::par(|par| write(par, old, [&part, &Part::default()], &[symbol(9)]));
            let written: Vec<u64> = Symbols::new(&written).iter().map(|symbol| symbol.n_value).collect();
            assert_eq!(written, [plain.as_slice(), &[9]].concat());
        }
    }

    #[test]
    fn matching_keeps_order_across_chunks() {
        let raw = table(3 * CHUNK as u64 + 5);
        let found = bald_test_support_par::par(|par| {
            Symbols::new(&raw).matching(par, 2..3 * CHUNK + 4, |index, symbol| {
                assert_eq!(index as u64, symbol.n_value);
                index % 1000 == 3
            })
        });
        let expected: Vec<usize> = (2..3 * CHUNK + 4).filter(|index| index % 1000 == 3).collect();
        assert_eq!(found, expected);
    }

    #[test]
    fn finds_whole_names_only() {
        let strings = b"\0_ab\0_abc\0_x\0_tail";
        let wanted = Wanted::new([&b"_abc"[..], b"_tail"]);
        let found: Vec<_> = [0, 1, 5, 10, 13, 40].map(|at| wanted.find(strings, at)).into();
        assert_eq!(found, [None, None, Some(&b"_abc"[..]), None, Some(&b"_tail"[..]), None]);
        let many: Vec<Vec<u8>> = (0..20).map(|len| vec![b'a'; len]).collect();
        let wanted = Wanted::new(many.iter().map(Vec::as_slice));
        assert_eq!(wanted.find(b"aaa\0", 1), Some(&b"aa"[..]));
        assert_eq!(wanted.find(b"aab\0", 1), None);
    }
}
