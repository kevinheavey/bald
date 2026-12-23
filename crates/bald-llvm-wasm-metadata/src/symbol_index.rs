//! Finds a symbol by name among the LTO inputs, which `--wrap` names and the
//! symbols of extracted native members do one by one.
use crate::wasm_metadata::Metadata;
use hashbrown::{DefaultHashBuilder, HashTable, hash_table::Entry};
use std::cell::RefCell;
use std::hash::BuildHasher as _;

/// The first few names are searched for; more build a table, which later
/// inputs extend. Removing an input needs a new index.
#[derive(Default)]
pub struct SymbolIndex(RefCell<State>);

#[derive(Default)]
struct State {
    searches: usize,
    /// The inputs that `symbols` holds.
    indexed: usize,
    /// One symbol of each name, by input and place, and whether any defines it.
    symbols: HashTable<(usize, usize, bool)>,
    hasher: DefaultHashBuilder,
}

fn defines(flags: u32) -> bool {
    !matches!(flags & 0x700, 0x400 | 0x500)
}

impl SymbolIndex {
    /// Whether an input defines `name`, or `None` if none mentions it.
    pub fn find(&self, inputs: &[(&[u8], Metadata<'_>)], name: &[u8]) -> Option<bool> {
        const SEARCHES: usize = 8;
        let state = &mut *self.0.borrow_mut();
        if state.searches < SEARCHES {
            state.searches += 1;
            let mut found = None;
            for (symbol, flags) in inputs.iter().flat_map(|(_, metadata)| &metadata.symbols) {
                if symbol.as_ref() == name {
                    if defines(*flags) {
                        return Some(true);
                    }
                    found = Some(false);
                }
            }
            return found;
        }
        let State { indexed, symbols, hasher, .. } = state;
        let name_at = |&(input, at, _): &(usize, usize, bool)| inputs[input].1.symbols[at].0.as_ref();
        for (input, (_, metadata)) in inputs.iter().enumerate().skip(*indexed) {
            for (at, (symbol, flags)) in metadata.symbols.iter().enumerate() {
                let symbol = symbol.as_ref();
                match symbols.entry(
                    hasher.hash_one(symbol),
                    |entry| name_at(entry) == symbol,
                    |entry| hasher.hash_one(name_at(entry)),
                ) {
                    Entry::Occupied(mut entry) => entry.get_mut().2 |= defines(*flags),
                    Entry::Vacant(entry) => _ = entry.insert((input, at, defines(*flags))),
                }
            }
        }
        *indexed = inputs.len();
        symbols.find(hasher.hash_one(name), |entry| name_at(entry) == name).map(|entry| entry.2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::borrow::Cow;

    #[test]
    fn index_answers_as_a_scan_does_while_inputs_come() {
        let mut inputs: Vec<(&[u8], Metadata<'_>)> = Vec::new();
        let index = SymbolIndex::default();
        for round in 0..30u32 {
            // Names recur within and across inputs, as definitions and references.
            let symbols = (0..9)
                .map(|i| {
                    let flags = [0x100, 0x200, 0x300, 0x400, 0x500][((i + round) % 5) as usize];
                    (format!("s{}", (i * 7 + round * 5) % 60).into_bytes(), flags)
                })
                .collect();
            let metadata = bald_llvm_lto_types::ModuleMetadata {
                adapter_symbols_ordered: false,
                triple: b"wasm32-unknown-unknown".to_vec(),
                linker_options: vec![],
                symbols,
            };
            inputs.push((&[], metadata.map_names(Cow::Owned)));
            for name in (0..70).map(|i| format!("s{i}")) {
                let flags = inputs.iter().flat_map(|(_, m)| &m.symbols).filter(|(n, _)| n.as_ref() == name.as_bytes());
                let expected = flags.map(|&(_, flags)| defines(flags)).reduce(|a, b| a | b);
                assert_eq!(index.find(&inputs, name.as_bytes()), expected, "{name} in round {round}");
            }
        }
    }
}
