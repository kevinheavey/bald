//! Put the objects in wasm-ld's order, and let the definitions follow.
use crate::object::Object;
use crate::winner::{Rules, record_definition};
use bald_wasm_binary::Ref;
use bald_wasm_load_symbols::Symbols;
use hashbrown::HashMap;

/// Put the object of an archive member behind the others. It is active.
#[inline]
pub fn admit<T>(
    (objects, active, members): (&mut Vec<T>, &mut Vec<bool>, &mut [Option<usize>]),
    member: usize,
    object: T,
) {
    members[member] = Some(objects.len());
    objects.push(object);
    active.push(true);
}

/// Leave out the objects of members that wasm-ld doesn't extract.
pub fn activate(active: &mut [bool], members: &[Option<usize>], unreached: &[usize]) {
    for &object in members {
        if let Some(object) = object {
            active[object] = true;
        }
    }
    for &member in unreached {
        if let Some(object) = members[member] {
            active[object] = false;
        }
    }
}

/// Where a layout puts each of its objects.
pub fn positions(layout: &[usize]) -> Vec<usize> {
    let mut position = vec![0; layout.len()];
    for (index, &object) in layout.iter().enumerate() {
        position[object] = index;
    }
    position
}

/// Put both slices in the order of the layout. This follows each cycle of
/// the permutation with swaps, in place.
pub fn permute<A, B>(first: &mut [A], second: &mut [B], layout: &[usize]) {
    let mut done = vec![false; layout.len()];
    for start in 0..layout.len() {
        let mut index = start;
        while !done[index] {
            done[index] = true;
            let source = layout[index];
            if source == start {
                break;
            }
            first.swap(index, source);
            second.swap(index, source);
            index = source;
        }
    }
}

/// Give each object the stops of its parse.
pub fn record_suspensions(objects: &mut [Object<'_>], suspensions: &[(usize, usize, usize)]) {
    objects.iter_mut().for_each(|object| object.suspensions.clear());
    for &(object, trigger, done) in suspensions {
        objects[object].suspensions.push((trigger, done));
    }
}

/// Move the recorded definitions to the new object indices. When a name was
/// defined twice, record them again in the new order instead, where equally
/// strong ones keep the first; the recorded IDs make that a cheap replay.
pub fn replay_definitions<'a>(
    slots: &mut Vec<Option<(&'a str, Ref)>>,
    order: &[usize],
    rebind: bool,
    symbols: &Symbols,
    objects: &[Object<'a>],
    active: &[bool],
    rules: Rules<'_>,
) -> Option<()> {
    if !rebind {
        move_definitions(slots, order, symbols);
        return Some(());
    }
    // A discarded-only name may never have had a slot. Clear the
    // existing slots and let record_definition grow them for new winners.
    slots.clear();
    for (index, &old) in order.iter().enumerate() {
        if active[index] {
            for symbol in symbols.get(old) {
                if symbol.definition {
                    record_definition(slots, symbol.id as usize, objects, rules, (index, symbol.index as usize))?;
                }
            }
        }
    }
    Some(())
}

/// Each name has one definition: follow the moved objects' own.
#[inline(always)]
fn move_definitions(slots: &mut [Option<(&str, Ref)>], order: &[usize], symbols: &Symbols) {
    // Match against the old positions only: a moved slot can equal another
    // object's old position, such as a discarded COMDAT copy at the same
    // symbol index, so collect the moves before applying any.
    let mut moves = Vec::new();
    for (index, &old) in order.iter().enumerate() {
        if index != old {
            for symbol in symbols.get(old) {
                let id = symbol.id as usize;
                if symbol.definition
                    && let Some(&Some((_, definition))) = slots.get(id)
                    && definition == (old, symbol.index as usize)
                {
                    moves.push((id, index));
                }
            }
        }
    }
    for &(id, index) in &moves {
        follow(&mut slots[id], index);
    }
}

fn follow(slot: &mut Option<(&str, Ref)>, index: usize) {
    if let Some((_, definition)) = slot {
        definition.0 = index;
    }
}

/// The file and symbol index of each (name ID, file) entry's first
/// definition, leaving out entries that repeat their name's last one:
/// each copy of an inline function repeats its entry.
pub fn first_definitions(symbols: &Symbols, entries: &[(usize, usize)]) -> Vec<Ref> {
    let (mut last, mut index) = (HashMap::new(), DefinitionIndex::default());
    let mut found = Vec::new();
    for &(id, file) in entries {
        if last.insert(id, file) != Some(file)
            && let Some(at) = index.find(symbols, file, id)
        {
            found.push((file, at));
        }
    }
    found
}

/// Looks up files' first definitions by name ID.
#[derive(Default)]
struct DefinitionIndex {
    /// How often each file was asked for one.
    asked: HashMap<usize, u32>,
    /// The first definition of each name in the files that were asked often.
    first: HashMap<(usize, u32), u32>,
}

impl DefinitionIndex {
    /// A few scans of a file cost less than building its index.
    const SCANS: u32 = 32;

    fn find(&mut self, symbols: &Symbols, file: usize, id: usize) -> Option<usize> {
        let symbols = symbols.get(file);
        let asked = self.asked.get(&file).copied().unwrap_or(0);
        if asked < Self::SCANS {
            self.asked.insert(file, asked + 1);
            let found = symbols.iter().find(|symbol| symbol.definition && symbol.id as usize == id)?;
            return Some(found.index as usize);
        }
        if asked == Self::SCANS {
            self.asked.insert(file, asked + 1);
            // The first of a name is entered last and stays.
            for symbol in symbols.iter().rev() {
                if symbol.definition {
                    self.first.insert((file, symbol.id), symbol.index);
                }
            }
        }
        self.first.get(&(file, id as u32)).map(|&index| index as usize)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_wasm_load_symbols::Symbol;

    /// A file can define a name twice, and references to it do not count.
    #[test]
    fn first_definitions_are_what_a_scan_finds() {
        let mut symbols = Symbols::default();
        for file in 0..3 {
            let mut recorded = symbols.start(file);
            for i in 0..60 {
                recorded.push(Symbol::new((i * 7 + file) % 41, i, (i + file) % 3 != 0));
            }
        }
        // Names met in turns, the third time in the files' reverse order.
        let mut entries: Vec<_> = (0..180).map(|i| (i % 45, i / 45)).collect();
        entries.extend_from_within(..);
        entries.extend((0..180).map(|i| (i % 45, 3 - i / 45)));
        let scan = |&(id, file): &(usize, usize)| {
            let symbol = symbols.get(file).iter().find(|s| s.definition && s.id as usize == id)?;
            Some((file, symbol.index as usize))
        };
        assert_eq!(first_definitions(&symbols, &entries), entries.iter().filter_map(scan).collect::<Vec<_>>());
        // Entries of the same name and file in a row are kept once.
        let doubled: Vec<_> = entries.iter().flat_map(|&entry| [entry, entry]).collect();
        assert_eq!(first_definitions(&symbols, &doubled), first_definitions(&symbols, &entries[..]));
    }

    /// 200,000 copies of functions that one large file defines.
    #[test]
    fn many_copies_of_a_large_files_definitions() {
        let mut symbols = Symbols::default();
        let mut recorded = symbols.start(0);
        (0..200_000).for_each(|i| recorded.push(Symbol::new(i, i, true)));
        let entries: Vec<_> = (0..200_000).rev().map(|id| (id, 0)).collect();
        assert!(first_definitions(&symbols, &entries).iter().rev().map(|&(_, index)| index).eq(0..200_000));
    }
}
