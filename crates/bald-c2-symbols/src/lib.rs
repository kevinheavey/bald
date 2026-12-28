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

pub mod owners;
pub mod reuse;

struct Definition {
    module: u32,
    key: Key,
    common: bool,
    pick_any: bool,
    native_first: bool,
}

#[derive(Default)]
pub struct Symbols {
    modules: Vec<u64>,
    locals: Map<Name, u32>,
    definitions: Map<Name, Definition>,
    imports: Set<Name>,
    largest: Set<Name>,
    references: Vec<(Name, Key)>,
    protected: Vec<Name>,
    pending: Vec<Key>,
    links: Map<Key, Range<usize>>,
    targets: Vec<Key>,
    incomplete: bool,
}

#[derive(Default)]
pub struct Lists {
    pub owners: owners::Owners,
    pub external: Vec<Key>,
    pub imported: Vec<Key>,
    pub discarded: Vec<Key>,
}

impl Symbols {
    /// Record the input order of the /GL units passed to C2. Its opaque
    /// tokens are valid for this call only and never leave the backend.
    pub fn module(&mut self, token: Key) -> Result<()> {
        self.modules.push(token as usize as u64);
        u32::try_from(self.modules.len())?;
        Ok(())
    }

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

    /// C2 can crash reading a profile if this compiler-generated termination
    /// helper is promoted to an indirect import. Keep the native thunk for
    /// both training and use. Ordinary imports still receive the hint.
    pub fn profile_imports(&mut self, machine: u16) {
        let terminate: &[u8] = if machine == 0x14c { b"___std_terminate" } else { b"__std_terminate" };
        self.imports.remove(terminate);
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

    pub fn local_name(&mut self, name: Name) {
        // A static can have the same spelling in unrelated modules.
        let index = self.modules.len() as u32;
        self.locals
            .entry(name)
            .and_modify(|old| {
                if *old != index {
                    *old = 0;
                }
            })
            .or_insert(index);
    }

    pub fn local(&mut self, key: Key) {
        // Includes the compiler's initializer and termination records.
        self.pending.push(key);
    }

    /// An earlier native LARGEST already satisfies native callers. A
    /// later IR pick-any can compete only when IR actually needs it.
    pub fn native_largest(&mut self, unit: &bald_c2_inputs::Unit, graph: &bald_c2_inputs::Graph) {
        self.largest.extend(unit.largest.iter().filter(|n| !graph.defined.contains(*n)).cloned());
    }

    pub fn has_largest(&self) -> bool {
        !self.largest.is_empty()
    }

    pub fn define(&mut self, name: Name, key: Key, common: bool, selection: u8) -> Result<()> {
        use std::collections::hash_map::Entry;
        if common || !matches!(selection, 1 | 2 | 6) {
            self.pending.push(key);
        }
        let native_first = selection == 2 && !self.largest.is_empty() && self.largest.contains(&name);
        let candidate =
            Definition { module: self.modules.len() as u32, key, common, pick_any: selection == 2, native_first };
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
                if !entry.get().native_first {
                    self.protected.push(name);
                }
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
        let mut delayed = Vec::new();
        for (name, definition) in &self.definitions {
            if definition.native_first && !self.incomplete {
                delayed.push(definition.key);
            } else if external.contains(name) {
                lists.external.push(definition.key);
            }
        }
        for (name, key) in self.references {
            if let Some(definition) = self.definitions.get(&name) {
                if !gc && definition.native_first {
                    self.pending.push(definition.key);
                } else if definition.key != key && gc {
                    let start = self.targets.len();
                    self.targets.push(definition.key);
                    self.links.insert(key, start..start + 1);
                }
            } else if self.imports.contains(&name) {
                lists.imported.push(key);
            }
        }
        if (!gc && delayed.is_empty()) || self.incomplete {
            return lists.finish(self.modules, self.locals, self.definitions);
        }
        if gc {
            self.pending.extend(&lists.external);
        } else {
            // /OPT:NOREF still resolves competing definitions. Keep every
            // other definition live, including local references to this one.
            self.pending.extend(self.definitions.values().filter(|d| !d.native_first).map(|d| d.key));
        }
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
        lists.external.extend(delayed.into_iter().filter(|key| live.contains(key)));
        lists.discarded.extend(self.definitions.values().filter(|d| !live.contains(&d.key)).map(|d| d.key));
        lists.finish(self.modules, self.locals, self.definitions)
    }
}

impl Lists {
    fn finish(mut self, modules: Vec<u64>, locals: Map<Name, u32>, definitions: Map<Name, Definition>) -> Self {
        if modules.len() > 1 {
            self.owners = owners::Owners::new(modules, locals, definitions);
        }
        self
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
    fn an_earlier_native_largest_satisfies_only_native_callers() {
        use bald_c2_inputs::{Graph, Inputs, Unit};
        let inputs = Inputs::parse(b"BC26\x64\x86\0\x03!").unwrap();
        let mut graph = Graph::new(&inputs, false).unwrap();
        let mut native = Unit::default();
        native.largest.push(name("selected"));
        let roots = Set::from_iter([name("selected"), name("entry")]);
        for gc in [true, false] {
            let run = |graph: &Graph, referenced| {
                let mut s = Symbols::default();
                s.native_largest(&native, graph);
                s.define(name("selected"), key(1), false, 2).unwrap();
                s.define(name("entry"), key(2), false, 1).unwrap();
                if referenced {
                    s.dependencies(key(2), 1).unwrap()[0] = key(1);
                }
                s.resolve(&roots, gc)
            };
            let native_only = run(&graph, false);
            assert_eq!(native_only.external, [key(2)]);
            assert_eq!(native_only.discarded, [key(1)]);
            let used = run(&graph, true);
            assert!(used.external.contains(&key(1)) && used.discarded.is_empty());
            graph.defined.insert(name("selected"));
            let later = run(&graph, false);
            assert!(later.external.contains(&key(1)) && later.discarded.is_empty());
            graph.defined.clear();
        }
    }

    #[test]
    fn codegen_owners_take_precedence_over_public_and_local_names() {
        let mut symbols = Symbols::default();
        symbols.module(key(0x198)).unwrap();
        symbols.define(name("vtable"), key(1), false, 2).unwrap();
        symbols.local_name(name("local"));
        symbols.local_name(name("ambiguous"));
        symbols.module(key(0x124)).unwrap();
        symbols.local_name(name("ambiguous"));
        symbols.local_name(name("other"));
        let mut owners = symbols.resolve(&Set::default(), false).owners;
        let code = [0x124u32, 0, 3].map(u32::to_le_bytes).concat();
        let data = [0x198u32, 0, 2].map(u32::to_le_bytes).concat();
        owners.collect(6, &code, &data).unwrap();
        owners.comdat(1, false, b"vtable");
        owners.comdat(2, true, b"other");
        owners.comdat(3, false, b"vtable");
        owners.comdat(4, true, b"local");
        owners.comdat(5, true, b"ambiguous");
        owners.comdat(6, true, b"other");
        assert_eq!(owners.finish(), [2u32, 1, 1, 2, 1, 0, 2].map(u32::to_le_bytes).concat());
        assert!(!graph().resolve(&Set::default(), true).owners.needed());
    }

    #[test]
    fn unknown_tokens_bad_sections_and_conflicts_are_rejected() {
        let pairs = |token: u32, section: u32| [token, 0, section].map(u32::to_le_bytes).concat();
        let mut s = Symbols::default();
        s.module(key(1)).unwrap();
        s.module(key(2)).unwrap();
        let mut owners = s.resolve(&Set::default(), true).owners;
        for invalid in [vec![1], pairs(3, 1), pairs(1, 0), pairs(2, 3)] {
            assert!(owners.collect(2, &invalid, &[]).is_err());
        }
        assert!(owners.collect(2, &pairs(1, 1), &pairs(2, 1)).is_err());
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
    fn profiles_keep_other_imports_and_only_exclude_the_target_termination_thunk() {
        for (machine, terminate) in
            [(0x14c, "___std_terminate"), (0x8664, "__std_terminate"), (0xaa64, "__std_terminate")]
        {
            let mut s = Symbols::default();
            for (i, symbol) in [terminate, "__std_exception_copy", "puts"].into_iter().enumerate() {
                s.reference(name(symbol), key(i + 1));
                s.import(name(symbol)).unwrap();
            }
            s.profile_imports(machine);
            assert_eq!(s.resolve(&Set::default(), true).imported, [key(2), key(3)]);
        }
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
