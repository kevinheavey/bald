//! Intern a link's symbol names from several threads.
//!
//! The threads fill one table with each name's first position, whatever
//! order they insert in; one pass over the symbols in input order then
//! gives the names the IDs that interning them one by one would.
use super::{NameId, NameTable, ObjectNames};
use bald_macho_input::SymbolName;
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering::Relaxed};

const EMPTY: u64 = u64::MAX;
/// Symbols a thread claims at a time.
const CLAIM: usize = 1 << 12;

/// By open addressing with linear probing, the upper half of each name's hash
/// above a number: its first position while threads insert, then its ID.
pub(super) struct Slots(Vec<AtomicU64>);

fn slot(hash: u64, number: usize) -> u64 {
    hash >> 32 << 32 | number as u64
}

fn number(slot: u64) -> usize {
    slot as u32 as usize
}

impl Slots {
    pub(super) fn find(&self, hash: u64, is: impl Fn(usize) -> bool) -> Option<usize> {
        let mut at = hash as usize & (self.0.len() - 1);
        loop {
            let held = self.0[at].load(Relaxed);
            if held == EMPTY {
                return None;
            }
            if held >> 32 == hash >> 32 && is(number(held)) {
                return Some(number(held));
            }
            at = (at + 1) & (self.0.len() - 1);
        }
    }
}

/// The table while threads insert into it: a slot holds the least position
/// of its name in `symbols`.
pub struct Shared<'n> {
    symbols: Vec<SymbolName<'n>>,
    slots: Slots,
    /// Each symbol's slot.
    slot_of: Vec<AtomicU32>,
    next: AtomicUsize,
}

impl<'n> Shared<'n> {
    pub fn new(symbols: Vec<SymbolName<'n>>) -> Self {
        // A slot's index must fit `slot_of`.
        assert!(symbols.len() < 1 << 30, "too many Mach-O symbols");
        let slots = (symbols.len() + symbols.len() / 16 + 1).next_power_of_two();
        Self {
            slots: Slots(std::iter::repeat_with(|| AtomicU64::new(EMPTY)).take(slots).collect()),
            slot_of: std::iter::repeat_with(|| AtomicU32::new(0)).take(symbols.len()).collect(),
            symbols,
            next: AtomicUsize::new(0),
        }
    }

    /// Insert symbols until every one is claimed, and return the positions of
    /// those whose names `is_kept` accepts. All ordering is relaxed: the
    /// symbols were written before the threads started, and joining them
    /// publishes the slots.
    pub fn work(&self, is_kept: impl Fn(&[u8]) -> bool) -> Vec<usize> {
        let mut kept = Vec::new();
        loop {
            let start = self.next.fetch_add(CLAIM, Relaxed);
            if start >= self.symbols.len() {
                return kept;
            }
            for at in start..self.symbols.len().min(start + CLAIM) {
                self.slot_of[at].store(self.insert(at) as u32, Relaxed);
                if is_kept(self.symbols[at].bytes()) {
                    kept.push(at);
                }
            }
        }
    }

    fn insert(&self, at: usize) -> usize {
        let (symbol, slots) = (self.symbols[at], &self.slots.0);
        let hash = symbol.raw_hash();
        let new = slot(hash, at);
        let mut index = hash as usize & (slots.len() - 1);
        loop {
            let mut held = slots[index].load(Relaxed);
            if held == EMPTY {
                match slots[index].compare_exchange(EMPTY, new, Relaxed, Relaxed) {
                    Ok(_) => return index,
                    Err(other) => held = other,
                }
            }
            if held >> 32 == hash >> 32 && self.symbols[number(held)].bytes() == symbol.bytes() {
                if new < held {
                    slots[index].fetch_min(new, Relaxed);
                }
                return index;
            }
            index = (index + 1) & (slots.len() - 1);
        }
    }

    /// Number the names in the order they first occur, once every thread has
    /// returned from `work`. `starts` holds each object's first symbol and then
    /// the number of symbols. The last value names the symbols at `kept`, in
    /// order.
    pub fn finish(
        mut self,
        starts: Vec<usize>,
        mut kept: Vec<usize>,
    ) -> (NameTable<'n>, ObjectNames, Vec<(NameId, &'n [u8])>) {
        let mut table = NameTable::default();
        table.storage.names.reserve(self.symbols.len() / 2);
        table.storage.hashes.reserve(self.symbols.len() / 2);
        let mut names = Vec::with_capacity(self.symbols.len());
        for (at, symbol) in self.symbols.iter().enumerate() {
            let held = self.slots.0[*self.slot_of[at].get_mut() as usize].get_mut();
            // A slot's number changes from its first position to its ID,
            // which is no more than that position and so below any later one.
            if number(*held) == at {
                *held = slot(*held, table.storage.names.len());
                table.storage.push_borrowed(symbol.bytes(), symbol.raw_hash());
            }
            let id = NameId::from_usize_unchecked(number(*held));
            names.push(id);
        }
        table.shared = Some(self.slots);
        kept.sort_unstable();
        let kept = kept.into_iter().map(|at| (names[at], self.symbols[at].bytes())).collect();
        (table, ObjectNames { starts, names }, kept)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_get_the_ids_of_serial_interning() {
        // Four objects, one empty, repeating names within and between them, with some
        // names that differ in one byte.
        let texts: Vec<String> = (0..50_000usize).map(|i| format!("_n{}", i * 7919 % 20_011)).collect();
        let symbols: Vec<_> = texts.iter().map(|text| SymbolName::new(text.as_bytes())).collect();
        let starts = vec![0, 10, 10, 30_000, symbols.len()];
        let shared = Shared::new(symbols.clone());
        let is_kept = |name: &[u8]| name.ends_with(b"77");
        let kept = std::thread::scope(|scope| {
            let threads: Vec<_> = (0..4).map(|_| scope.spawn(|| shared.work(is_kept))).collect();
            threads.into_iter().flat_map(|thread| thread.join().unwrap()).collect()
        });
        let (mut table, object_names, kept) = shared.finish(starts, kept);
        let mut serial = NameTable::default();
        let ids: Vec<_> = symbols.iter().map(|&symbol| serial.intern_hashed_unchecked(symbol)).collect();
        assert_eq!(object_names.names, ids);
        assert_eq!((table.len(), table.name_bytes()), (serial.len(), serial.name_bytes()));
        let expected: Vec<_> = (ids.iter().zip(&symbols))
            .filter(|(_, name)| is_kept(name.bytes()))
            .map(|(&id, name)| (id, name.bytes()))
            .collect();
        assert_eq!(kept, expected);
        // Later names continue the numbering, and old ones are found.
        for (&id, symbol) in ids.iter().zip(&symbols) {
            assert_eq!(&table[id], symbol.bytes());
            assert_eq!(table.hash(id), symbol.raw_hash());
            assert_eq!(table.find(symbol.bytes()), Some(id));
        }
        assert_eq!(table.find(b"_later"), None);
        for name in [b"_later".as_slice(), b"_n7", b"_last", b"_later"] {
            assert_eq!(table.intern_unchecked(name), serial.intern_unchecked(name));
            assert_eq!(table.try_intern(name), serial.try_intern(name));
            assert_eq!(table.intern_hashed_unchecked(SymbolName::new(b"_n8")), serial.find(b"_n8").unwrap());
            assert_eq!(table.find(name), serial.find(name));
        }
    }

    #[test]
    fn no_symbols_make_an_empty_table() {
        let shared = Shared::new(Vec::new());
        let kept = shared.work(|_| true);
        let (table, _, kept) = shared.finish(vec![0], kept);
        assert!(table.is_empty() && kept.is_empty());
        assert_eq!(table.find(b"_n"), None);
    }
}
