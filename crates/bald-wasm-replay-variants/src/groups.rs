//! What the COMDAT groups of the objects hold.
use bald_wasm_load_order_types::Groups;
use bald_wasm_load_symbols::Symbols;
use bald_wasm_names::names::Names;
use bald_wasm_object::object::{ComdatKind, Object, Symbol};
use hashbrown::HashMap;

/// How a group would list what a symbol defines.
fn entry(symbol: &Symbol<'_>) -> Option<(ComdatKind, u32)> {
    if symbol.undefined() || symbol.common() || symbol.absolute() {
        return None;
    }
    let kind = match symbol.kind {
        0 => ComdatKind::Function,
        1 => ComdatKind::Data,
        2 => ComdatKind::Global,
        4 => ComdatKind::Tag,
        _ => return None,
    };
    Some((kind, symbol.index))
}

/// The groups with one definition, which has their name: weak or strong.
const WEAK: u8 = 1;
const STRONG: u8 = 2;
/// Any other group, or a name in one.
const OTHER: u8 = 4;

/// Marks of names. Only one of them fits files that agree.
struct Marks(Vec<u8>);
impl Marks {
    #[inline]
    fn add(&mut self, id: usize, mark: u8) -> bool {
        self.0[id] |= mark;
        self.0[id] == mark
    }
}

/// Whether two objects with the same group define the same names in it, as strongly, and no name is in two groups. Compilers see to
/// that. Most of their groups hold one function or variable, whose name the group has, so that nothing has to be compared.
pub fn agree(objects: &[Object<'_>], symbols: &Symbols, names: &Names<'_>) -> bool {
    let mut marks = Marks(Vec::new());
    let mut others: HashMap<&str, Vec<u32>> = HashMap::new();
    let mut owners: HashMap<u32, &str> = HashMap::new();
    let mut slots = Vec::new();
    let mut held = Vec::new();
    // The mark of each group.
    let mut plain = Vec::new();
    for (at, object) in objects.iter().enumerate().filter(|(_, object)| !object.comdats.is_empty()) {
        marks.0.resize(names.symbol_count(), 0);
        // The group of each data segment, and then of each function.
        let segments = object.data.len();
        slots.clear();
        slots.resize(segments + object.imports.len() + object.code.len(), u32::MAX);
        for (number, group) in object.comdats.iter().enumerate() {
            for &(kind, index) in &group.entries {
                match kind {
                    ComdatKind::Data => slots[index as usize] = number as u32,
                    ComdatKind::Function => slots[segments + index as usize] = number as u32,
                    ComdatKind::Global | ComdatKind::Tag | ComdatKind::Custom => {}
                }
            }
        }
        held.clear();
        plain.clear();
        plain.resize(object.comdats.len(), 0);
        for row in symbols.get(at).iter().filter(|row| row.grouped) {
            let symbol = &object.symbols[row.index as usize];
            let number = match symbol.kind {
                0 => slots[segments + symbol.index as usize],
                1 => slots[symbol.index as usize],
                _ => {
                    let entry = entry(symbol);
                    let holds = |group: &bald_wasm_object::object::Comdat<'_>| {
                        entry.is_some_and(|e| group.entries.contains(&e))
                    };
                    object.comdats.iter().position(holds).map_or(u32::MAX, |number| number as u32)
                }
            };
            let Some(group) = object.comdats.get(number as usize) else { continue };
            held.push((number, row.id * 2 + u32::from(row.weak)));
            let named = plain[number as usize] == 0 && symbol.name == group.name;
            plain[number as usize] = if !named {
                OTHER
            } else if row.weak {
                WEAK
            } else {
                STRONG
            };
        }
        for &(number, key) in &held {
            if plain[number as usize] != OTHER && !marks.add(key as usize / 2, plain[number as usize]) {
                return false;
            }
        }
        if plain.iter().all(|&plain| plain == WEAK || plain == STRONG) {
            continue;
        }
        held.retain(|&(number, _)| plain[number as usize] == OTHER);
        held.sort_unstable();
        for (number, group) in
            object.comdats.iter().enumerate().filter(|&(number, _)| plain[number] == 0 || plain[number] == OTHER)
        {
            let first = held.partition_point(|&(other, _)| (other as usize) < number);
            let own = held[first..].iter().take_while(|&&(other, _)| other as usize == number);
            let keys: Vec<u32> = own.map(|&(_, key)| key).collect();
            let alone = names.find(group.name).is_none_or(|id| marks.add(id, OTHER))
                && keys.iter().all(|&key| {
                    *owners.entry(key / 2).or_insert(group.name) == group.name && marks.add(key as usize / 2, OTHER)
                });
            if !alone || *others.entry(group.name).or_insert_with(|| keys.clone()) != keys {
                return false;
            }
        }
    }
    true
}

/// The groups of all objects.
pub fn all(objects: &[Object<'_>]) -> Groups {
    let mut found = Groups::default();
    let mut numbers = HashMap::new();
    for (at, object) in objects.iter().enumerate() {
        let mut holds = HashMap::new();
        let mut own = Vec::with_capacity(object.comdats.len());
        for group in &object.comdats {
            let next = numbers.len();
            let number = *numbers.entry(group.name).or_insert(next);
            own.push(number);
            holds.extend(group.entries.iter().map(|&(kind, index)| ((kind as u8, index), number)));
        }
        found.objects.push(own);
        if holds.is_empty() {
            continue;
        }
        for (index, symbol) in object.symbols.iter().enumerate() {
            let number = entry(symbol).and_then(|(kind, index)| holds.get(&(kind as u8, index)));
            if let Some(&number) = number {
                found.members.insert((at, index as u32), number);
            }
        }
    }
    found.count = numbers.len();
    found
}
