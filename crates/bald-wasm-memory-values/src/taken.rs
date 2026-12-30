//! Table entries and globals for the addresses that relocations take.
use bald_wasm_binary::Ref;
use bald_wasm_object::object::{Object, Reloc, Symbol};
use bald_wasm_values::numbers::{AddressGlobals, Entries};
use hashbrown::HashSet;
use std::collections::BTreeMap;

/// The functions whose address something takes, and the symbols whose address is in a global.
pub struct Taken<'a> {
    pub entries: Entries,
    pub globals: AddressGlobals<'a>,
    /// The functions among them that no loader can replace by another one.
    pub pinned: HashSet<u64>,
}

impl<'a> Taken<'a> {
    /// `loaded` are the globals that a loader fills in. The module's own come after `globals` others.
    pub fn new(loaded: BTreeMap<Ref, u32>, globals: u32) -> Self {
        Self { entries: Entries::default(), globals: AddressGlobals::new(loaded, globals), pinned: HashSet::new() }
    }

    /// Give function `value`, which is symbol `s`, a table entry.
    #[inline]
    pub fn function(&mut self, s: &Symbol<'_>, value: u64) {
        if !(s.weak() && !s.local() && s.flags & 4 == 0) {
            self.pinned.insert(value);
        }
        self.entries.add(value);
    }

    /// Give symbol `r` a table entry, if it has a number and isn't `served` by a loader.
    #[inline]
    fn entry(&mut self, s: &Symbol<'_>, r: Ref, value: impl Fn(Ref) -> Option<u64>, served: bool) {
        if !served && let Some(value) = value(r) {
            self.function(s, value);
        }
    }

    /// Give out what relocations of object `o` ask for. `value` is the number of a function that isn't a stub. A loader has the
    /// address of what is `loaded`. Data asks it for those of functions too, if `movable`.
    #[inline]
    pub fn relocations(
        &mut self,
        objects: &[Object<'a>],
        o: usize,
        relocs: impl Iterator<Item = Reloc>,
        resolve: impl Fn(Ref) -> Ref,
        value: impl Fn(Ref) -> Option<u64>,
        loaded: impl Fn(Ref) -> bool,
        movable: bool,
    ) {
        for r in relocs {
            let entry = matches!(r.kind, 1 | 2 | 12 | 18 | 19 | 24);
            let global = matches!(r.kind, 7 | 13);
            if entry {
                let target = resolve((o, r.index()));
                // PIC data takes an address that a loader has from the loader's
                // import, in __wasm_apply_data_relocs.
                let served = movable && matches!(r.kind, 2 | 19) && loaded(target);
                self.entry(&objects[target.0].symbols[target.1], target, &value, served);
            } else if global {
                let target = resolve((o, r.index()));
                let s = &objects[target.0].symbols[target.1];
                if objects[o].symbols[r.index()].kind == 0 {
                    // A function the loader's GOT.func import serves needs no
                    // table slot, even when a call gives it an index: wasm-ld
                    // leaves it out of the table and of dylink.0's table size.
                    self.entry(s, target, &value, loaded(target));
                }
                if s.kind <= 1 {
                    self.globals.add(target, || s.undefined().then(|| (s.kind, s.name, value(target))));
                }
            }
        }
    }
}
