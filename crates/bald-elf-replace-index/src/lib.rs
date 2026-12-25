#![forbid(unsafe_code)]

//! Relink symbol facts, with separate lazy name and archive-provider indices.
use bald_elf_replace_elf::{SYMBOL_SIZE, Symbol, string};
use bald_elf_types::{SHN_UNDEF, STB_LOCAL};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::cell::OnceCell;

/// One input's symbol table and whether it is an archive member.
pub struct Symbols<'a> {
    pub symtab: &'a [u8],
    pub strtab: &'a [u8],
    pub first_global: usize,
    pub archive: bool,
}

/// A global symbol of a table: its name's hash, its index, and whether it
/// is defined, and weak.
#[derive(Clone, Copy)]
pub struct Global {
    pub hash: u64,
    pub symbol: u32,
    pub defined: bool,
    pub weak: bool,
}

impl Global {
    /// Read the indexed row again for the exact comparison after hash lookup.
    pub fn name<'a>(self, symtab: &[u8], strtab: &'a [u8]) -> Option<&'a [u8]> {
        let symbol = Symbol::read(symtab, self.symbol as usize * SYMBOL_SIZE)?;
        string(strtab, symbol.name)
    }
}

/// Every table's globals and the tables whose symbols could not all be read.
/// Selection alone needs first archive providers, not a sorted name index.
pub struct Lookup {
    globals: Vec<Vec<Global>>,
    unreadable: Vec<usize>,
    archives: Vec<bool>,
    index: OnceCell<SortedIndex<Vec<u128>>>,
    providers: OnceCell<FxHashMap<u64, usize>>,
}

impl Lookup {
    #[inline]
    pub fn globals(&self) -> &[Vec<Global>] {
        &self.globals
    }
    #[inline]
    pub fn unreadable(&self) -> &[usize] {
        &self.unreadable
    }

    pub fn new<'a>(tables: impl IndexedParallelIterator<Item = Symbols<'a>>) -> Self {
        let read: Vec<_> = tables.map(|table| (table.archive, indexed(&table))).collect();
        let mut globals = Vec::with_capacity(read.len());
        let mut archives = Vec::with_capacity(read.len());
        let mut unreadable = Vec::new();
        for (k, (archive, found)) in read.into_iter().enumerate() {
            archives.push(archive);
            if found.is_none() {
                unreadable.push(k);
            }
            globals.push(found.unwrap_or_default());
        }
        Self { globals, archives, unreadable, index: OnceCell::new(), providers: OnceCell::new() }
    }
}
impl Lookup {
    /// Globals named by `hash`, in table and symbol order.
    pub fn named<'s>(&'s self, par: &bald_par::Par, hash: u64) -> impl Iterator<Item = (usize, Global)> + use<'s> {
        // rayon-in-once: a std::cell::OnceCell, which no other thread can reach.
        let index = self.index.get_or_init(|| {
            // Each table's entries written to their place on every core: gathered on one
            // thread, the millions of a Rust link's archive members took 20 ms.
            let total = self.globals.iter().map(Vec::len).sum();
            let mut index = if rayon::current_num_threads() == 1 || self.globals.len() <= 1 {
                let mut index = Vec::with_capacity(total);
                for (k, found) in self.globals.iter().enumerate() {
                    index.extend(rows(k, found));
                }
                index
            } else {
                let mut index = vec![0u128; total];
                let mut rest = &mut index[..];
                let mut places = Vec::with_capacity(self.globals.len());
                for found in &self.globals {
                    let (place, after) = rest.split_at_mut(found.len());
                    places.push(place);
                    rest = after;
                }
                par.into_iter(places).zip(par.iter(&self.globals)).enumerate().for_each(|(k, (place, found))| {
                    place.iter_mut().zip(rows(k, found)).for_each(|(slot, row)| *slot = row);
                });
                index
            };
            par.sort_unstable(&mut index);
            SortedIndex(index)
        });
        matching(index, hash).map(|(k, at)| (k, self.globals[k][at]))
    }
}

impl Lookup {
    /// The first archive defining the hash, including weak definitions, just
    /// as the sorted name index does. Reuse that index if another proof built it.
    pub fn provider(&self, hash: u64) -> Option<usize> {
        if let Some(index) = self.index.get() {
            return self.first_provider(matching(index, hash).map(|(k, at)| (k, self.globals[k][at])));
        }
        let providers = self.providers.get_or_init(|| {
            let mut providers = FxHashMap::default();
            for (k, globals) in self.globals.iter().enumerate() {
                if !self.archives[k] {
                    continue;
                }
                for g in globals.iter().filter(|g| g.defined) {
                    providers.entry(g.hash).or_insert(k);
                }
            }
            providers
        });
        providers.get(&hash).copied()
    }

    /// Late selection shares the full index with subsequent binding queries.
    pub fn indexed_provider(&self, par: &bald_par::Par, hash: u64) -> Option<usize> {
        self.first_provider(self.named(par, hash))
    }

    fn first_provider(&self, mut named: impl Iterator<Item = (usize, Global)>) -> Option<usize> {
        named.find(|&(k, g)| g.defined && self.archives[k]).map(|(k, _)| k)
    }
}

/// Fetch the start of the name of a symbol a few after `index`. A string table's order is not its symbols', and waiting
/// for each name in turn was most of a pass over the objects of a large link.
#[inline]
pub fn prefetch_name(symtab: &[u8], strtab: &[u8], index: usize) {
    const AHEAD: usize = 12;
    let name = symtab.get((index + AHEAD) * SYMBOL_SIZE..).and_then(|row| row.first_chunk());
    if let Some(start) = name.and_then(|&name| strtab.get(u32::from_le_bytes(name) as usize..)) {
        for part in start.chunks(32).take(2) {
            bald_parallel_write::prefetch_read(&part[0]);
        }
    }
}

pub fn name_hash(name: &[u8]) -> u64 {
    use std::hash::{BuildHasher as _, Hasher as _};
    let mut hasher = rustc_hash::FxBuildHasher.build_hasher();
    hasher.write(name);
    hasher.finish()
}

/// `table`'s globals, or `None` if one cannot be read.
fn indexed(table: &Symbols<'_>) -> Option<Vec<Global>> {
    globals(table, |strtab, at| string(strtab, at).map(name_hash))
}

/// Those of `table`'s globals that `hash` gives a name's hash for, by the place of the name in the string table; `None`
/// if a symbol cannot be read.
pub fn globals(table: &Symbols<'_>, hash: impl Fn(&[u8], u32) -> Option<u64>) -> Option<Vec<Global>> {
    let mut found = Vec::new();
    let count = table.symtab.len() / SYMBOL_SIZE;
    for index in table.first_global.min(count)..count {
        prefetch_name(table.symtab, table.strtab, index);
        let symbol = Symbol::read(table.symtab, index * SYMBOL_SIZE)?;
        if symbol.binding() == STB_LOCAL {
            continue;
        }
        let Some(hash) = hash(table.strtab, symbol.name) else {
            continue;
        };
        found.push(Global {
            hash,
            symbol: index as u32,
            defined: symbol.shndx != u32::from(SHN_UNDEF),
            weak: symbol.binding() == bald_elf_types::STB_WEAK,
        });
    }
    Some(found)
}

#[cfg(test)]
mod tests;

/// Constructed only at publication, after sorting by hash, table and ordinal.
struct SortedIndex<T>(T);

/// Numeric order preserves the (hash, table, global) tie breakers.
/// Each 16-byte row can be zero-initialized and sorted as a single integer.
fn key(hash: u64, table: u32, global: u32) -> u128 {
    (u128::from(hash) << 64) | (u128::from(table) << 32) | u128::from(global)
}

/// The rows of one table's globals.
fn rows(table: usize, found: &[Global]) -> impl Iterator<Item = u128> + '_ {
    found.iter().enumerate().map(move |(at, global)| key(global.hash, table as u32, at as u32))
}

/// Exact names are checked by the caller.
fn matching(index: &SortedIndex<impl AsRef<[u128]>>, hash: u64) -> impl Iterator<Item = (usize, usize)> + '_ {
    let index = index.0.as_ref();
    let start = key(hash, 0, 0);
    let at = index.partition_point(|&row| row < start);
    index[at..]
        .iter()
        .take_while(move |&&row| (row >> 64) as u64 == hash)
        .map(|&row| ((row >> 32) as u32 as usize, row as u32 as usize))
}
