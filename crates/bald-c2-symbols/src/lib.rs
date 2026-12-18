//! Build C2's three handle lists after library selection. Internal references
//! use compiler handles, including for local symbols which have no unique
//! external spelling. Only cross-object references are joined by name.
use anyhow::{Result, ensure};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};
use std::ffi::c_void;
use std::ops::Range;
use std::rc::Rc;

// Opaque identifiers borrowed from one C2 session. Never dereference them.
type Key = *const c_void;
type Name = Rc<[u8]>;

struct Definition {
    key: Key,
    common: bool,
    pick_any: bool,
}

#[derive(Default)]
pub struct Symbols {
    definitions: Map<Name, Definition>,
    imports: Set<Name>,
    references: Vec<(Name, Key)>,
    protected: Vec<Name>,
    pending: Vec<Key>,
    links: Map<Key, Range<usize>>,
    targets: Vec<Key>,
    incomplete: bool,
}

#[derive(Default)]
pub struct Lists {
    pub external: Vec<Key>,
    pub imported: Vec<Key>,
    pub discarded: Vec<Key>,
}

impl Symbols {
    pub fn import(&mut self, name: Name) -> Result<()> {
        ensure!(
            !self.definitions.contains_key(&name),
            "duplicate symbol {} defined by /GL and an import library",
            String::from_utf8_lossy(&name)
        );
        if !name.starts_with(b"__imp_") {
            self.imports.insert(name);
        }
        Ok(())
    }

    pub fn reference(&mut self, name: Name, key: Key) {
        self.references.push((name, key));
    }

    pub fn weak_target(&mut self, target: Name) {
        // A reference to a weak destructor can arrive via a vtable.
        // Retain the fallback's whole dependency chain without making
        // it externally callable or forcing extraction of any library.
        self.protected.push(target);
    }

    pub fn local(&mut self, key: Key) {
        // Includes the compiler's initializer and termination records.
        self.pending.push(key);
    }

    pub fn define(&mut self, name: Name, key: Key, common: bool, selection: u8) -> Result<()> {
        use std::collections::hash_map::Entry;
        if common || !matches!(selection, 1 | 2 | 6) {
            self.pending.push(key);
        }
        let candidate = Definition { key, common, pick_any: selection == 2 };
        match self.definitions.entry(name.clone()) {
            Entry::Vacant(entry) => {
                entry.insert(candidate);
            }
            Entry::Occupied(mut entry) => {
                let old = entry.get();
                if old.common && !candidate.common {
                    // The old handle may now be undefined. Never give a
                    // stale handle to the code generator.
                    entry.insert(candidate);
                } else {
                    ensure!(
                        candidate.common || (old.pick_any && candidate.pick_any),
                        "duplicate /GL definition of {}",
                        String::from_utf8_lossy(&name)
                    );
                }
                self.protected.push(name);
            }
        }
        Ok(())
    }

    pub fn disable_gc(&mut self) {
        self.incomplete = true;
    }

    /// Reserve exactly the span returned by C2's dependency count query.
    /// No per-function allocations and no ownership of the handle values.
    pub fn dependencies(&mut self, key: Key, count: usize) -> Result<&mut [Key]> {
        let start = self.targets.len();
        self.targets.try_reserve(count)?;
        self.targets.resize(start + count, std::ptr::null());
        if self.links.insert(key, start..start + count).is_some() {
            self.disable_gc();
        }
        Ok(&mut self.targets[start..])
    }

    pub fn resolve(mut self, external: &Set<Name>, gc: bool) -> Lists {
        let mut lists = Lists::default();
        for (name, definition) in &self.definitions {
            if external.contains(name) {
                lists.external.push(definition.key);
            }
        }
        for (name, key) in self.references {
            if let Some(definition) = self.definitions.get(&name) {
                if definition.key != key && gc {
                    let start = self.targets.len();
                    self.targets.push(definition.key);
                    self.links.insert(key, start..start + 1);
                }
            } else if self.imports.contains(&name) {
                lists.imported.push(key);
            }
        }
        if !gc || self.incomplete {
            return lists;
        }
        self.pending.extend(&lists.external);
        for name in self.protected {
            if let Some(d) = self.definitions.get(&name) {
                self.pending.push(d.key);
            }
        }
        let mut live = Set::default();
        live.reserve(self.definitions.len());
        while let Some(key) = self.pending.pop() {
            if live.insert(key)
                && let Some(range) = self.links.get(&key)
            {
                self.pending.extend_from_slice(&self.targets[range.clone()]);
            }
        }
        lists.discarded.extend(self.definitions.values().filter(|d| !live.contains(&d.key)).map(|d| d.key));
        lists
    }
}

#[cfg(test)]
mod tests {
    use super::{Key, Name, Set, Symbols};

    fn key(n: usize) -> Key {
        std::ptr::without_provenance(n)
    }

    fn name(x: &str) -> Name {
        Name::from(x.as_bytes())
    }

    fn graph() -> Symbols {
        let mut s = Symbols::default();
        for (i, n) in
            ["main", "a", "b", "unused", "also_unused", "callback", "weak", "fallback", "data"].iter().enumerate()
        {
            s.define(name(n), key(i + 1), false, if *n == "data" { 0 } else { 2 }).unwrap();
        }
        // main references a by its definition handle and b by a different
        // handle in another module. A disconnected cycle is removable.
        s.dependencies(key(1), 2).unwrap().copy_from_slice(&[key(2), key(13)]);
        s.reference(name("b"), key(13));
        s.dependencies(key(4), 1).unwrap()[0] = key(5);
        s.dependencies(key(5), 1).unwrap()[0] = key(4);
        s.local(key(10));
        s.dependencies(key(10), 1).unwrap()[0] = key(6);
        s.weak_target(name("weak"));
        s.dependencies(key(7), 1).unwrap()[0] = key(8);
        s
    }

    #[test]
    fn discard_only_disconnected_comdats() {
        let mut roots = Set::default();
        roots.insert(name("main"));
        let mut lists = graph().resolve(&roots, true);
        assert_eq!(lists.external, [key(1)]);
        lists.discarded.sort_unstable();
        assert_eq!(lists.discarded, [key(4), key(5)]);
        roots.insert(name("unused"));
        assert!(graph().resolve(&roots, true).discarded.is_empty());
    }

    #[test]
    fn no_ref_or_unsupported_dependency_information_leaves_gc_to_c2() {
        let mut s = graph();
        s.disable_gc();
        let roots = Set::default();
        assert!(s.resolve(&roots, true).discarded.is_empty());
        assert!(graph().resolve(&roots, false).discarded.is_empty());
    }

    #[test]
    fn output_only_the_final_handles_for_definitions_and_code_imports() {
        let mut s = Symbols::default();
        s.define(name("chosen"), key(1), true, 0).unwrap();
        s.define(name("chosen"), key(2), false, 0).unwrap();
        assert!(s.define(name("chosen"), key(3), false, 0).is_err());
        assert!(s.import(name("chosen")).is_err());
        for (id, n) in [(4, "function"), (5, "__imp_function")] {
            s.reference(name(n), key(id));
            s.import(name(n)).unwrap();
        }
        let mut roots = Set::default();
        roots.insert(name("chosen"));
        let lists = s.resolve(&roots, true);
        assert_eq!(lists.external, [key(2)]);
        assert_eq!(lists.imported, [key(4)]);
        assert!(lists.discarded.is_empty());
    }
}
