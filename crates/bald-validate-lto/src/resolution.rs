//! Compiler-generated instructions remain trusted. The input symbol
//! decisions, module identities and externally observable definitions do not.
use crate::{Mode, Producer};
use bald_validate::Error::{self, Contradiction, Unsupported};
use bald_validate_bitcode::{self as bitcode, Binding, Module, Stage};
use bald_validate_elf::parse;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Native,
    Dynamic,
    Ir(usize, Binding),
}

pub(super) struct Scope<'a> {
    roots: BTreeSet<&'a str>,
    owners: BTreeMap<&'a str, Owner>,
}

impl<'a> Scope<'a> {
    pub fn new(native: &[&'a [u8]], modules: &[Module<'a>], hosted: bool) -> Result<Self, Error> {
        let names =
            modules.iter().flat_map(|m| m.symbols.iter().map(|(name, _)| name.as_bytes())).collect::<BTreeSet<_>>();
        let mut roots = BTreeSet::new();
        let mut owners = BTreeMap::new();
        let mut start = false;
        for bytes in native {
            let obj = parse(bytes).map_err(|e| Unsupported(e.to_string()))?;
            for s in obj.symbols.iter().filter(|s| s.bind != 0) {
                // Hosted CRT definitions unrelated to any IR name are checked
                // by the native validator. They cannot affect plugin decisions.
                if hosted && s.name != b"_start" && !names.contains(s.name) {
                    continue;
                }
                let name = std::str::from_utf8(s.name).map_err(|_| Unsupported("native symbol name".into()))?;
                if obj.kind != 1 || s.bind != 1 || s.vis != 0 || !matches!(s.kind, 0 | 2) || name.is_empty() {
                    return Err(Unsupported("expected native entry with strong functions only".into()));
                }
                if s.section == 0 {
                    roots.insert(name);
                } else if obj.sections.get(s.section).is_none_or(|sec| sec.flags & 6 != 6) {
                    return Err(Unsupported("expected executable native definition".into()));
                } else if name == "_start" {
                    start = true;
                } else if s.kind != 2 || owners.insert(name, Owner::Native).is_some() {
                    return Err(Unsupported(format!("unsupported native definition {name}")));
                }
            }
        }
        if !start || roots.is_empty() {
            return Err(Unsupported("native entry needs _start and external references".into()));
        }
        for (i, module) in modules.iter().enumerate() {
            let mut names = BTreeSet::new();
            for &(name, binding) in &module.symbols {
                if !names.insert(name) || name == "_start" {
                    return Err(Unsupported(format!("repeated or reserved symbol {name}")));
                }
                let candidate = Owner::Ir(i, binding);
                match binding {
                    Binding::Undefined => {}
                    Binding::Weak => {
                        owners.entry(name).or_insert(candidate);
                    }
                    Binding::Strong => {
                        if !matches!(owners.insert(name, candidate), None | Some(Owner::Ir(_, Binding::Weak))) {
                            return Err(Contradiction(format!("multiple strong definitions of {name}")));
                        }
                    }
                    Binding::Imported => return Err(Unsupported("post-import linkage in original IR".into())),
                }
            }
        }
        if hosted {
            for &(name, _) in modules.iter().flat_map(|m| &m.symbols) {
                owners.entry(name).or_insert(Owner::Dynamic);
            }
            // A regular object can reference both an IR definition and a
            // function the IR also imports. Only IR winners must survive
            // codegen. Native and DSO references stay in the projected link,
            // with generated calls checked separately by generated().
            roots.retain(|name| matches!(owners.get(name), Some(Owner::Ir(..))));
        }
        Ok(Self { roots, owners })
    }

    pub fn prevailing(&self) -> usize {
        self.owners.values().filter(|owner| matches!(owner, Owner::Ir(..))).count()
    }

    // p: prevailing, l: final in this linkage unit, x: externally visible.
    // Bald's LLVMgold adapter records x only on the prevailing definition.
    // LLVM lld 18 records x on all rows used by a regular object and
    // clears l on rows encountered after publishing the prevailing IR row.
    fn flags(&self, producer: Producer, module: usize, name: &str) -> Result<String, Error> {
        let owner = self.owners.get(name).ok_or_else(|| Unsupported(format!("external IR reference {name}")))?;
        if *owner == Owner::Dynamic {
            return Ok(String::new());
        }
        let prevailing = matches!(owner,Owner::Ir(i, _) if *i == module);
        let mut flags = String::new();
        if prevailing {
            flags.push('p');
        }
        if producer == Producer::Bald || !matches!(owner,Owner::Ir(i,_) if *i < module) {
            flags.push('l');
        }
        if (prevailing || producer == Producer::Lld18) && (self.roots.contains(name) || *owner == Owner::Native) {
            flags.push('x');
        }
        Ok(flags)
    }

    pub fn decisions(
        &self,
        producer: Producer,
        files: &[(&str, &[u8])],
        modules: &[Module<'_>],
        recorded: &[u8],
    ) -> Result<usize, Error> {
        let mut lines = std::str::from_utf8(recorded)
            .map_err(|_| Contradiction("invalid resolution text".into()))?
            .split_terminator('\n');
        let mut count = 0;
        for (i, module) in modules.iter().enumerate() {
            let file = files[i].0;
            if lines.next() != Some(file) {
                return Err(Contradiction(format!("expected plugin module {file}")));
            }
            for &(name, _) in &module.symbols {
                let flags = self.flags(producer, i, name)?;
                if lines.next() != Some(&format!("-r={file},{name},{flags}")) {
                    return Err(Contradiction(format!("wrong plugin resolution for {file}:{name}")));
                }
                count += 1;
            }
        }
        if lines.next().is_some() {
            return Err(Contradiction("extra plugin resolution rows".into()));
        }
        Ok(count)
    }

    /// Follow module declarations only through functions actually present
    /// as imports in this snapshot. An unrelated prevailing definition
    /// alone cannot authorize an additional post-import symbol.
    fn reachable<'b>(&self, modules: &[Module<'b>], i: usize, after: &Module<'_>) -> BTreeSet<&'b str> {
        let imported =
            after.symbols.iter().filter_map(|&(n, b)| (b == Binding::Imported).then_some(n)).collect::<BTreeSet<_>>();
        let mut allowed = BTreeSet::new();
        let mut visited = BTreeSet::new();
        let mut work = vec![i];
        while let Some(index) = work.pop() {
            if !visited.insert(index) {
                continue;
            }
            // With several definitions in one source module we cannot
            // attribute a new declaration to a particular imported body.
            if index != i && modules[index].symbols.iter().filter(|(_, b)| *b != Binding::Undefined).count() != 1 {
                continue;
            }
            for &(name, binding) in &modules[index].symbols {
                if index == i || binding == Binding::Undefined {
                    allowed.insert(name);
                }
                if binding == Binding::Undefined
                    && imported.contains(name)
                    && let Some(Owner::Ir(next, Binding::Strong)) = self.owners.get(name)
                {
                    work.push(*next);
                }
            }
        }
        allowed
    }

    /// Check import ownership. Whether LLVM should import a body and
    /// what instructions that body contains remain compiler decisions.
    pub fn imports(&self, modules: &[Module<'_>], saved: &[&[u8]]) -> Result<usize, Error> {
        if saved.len() != modules.len() {
            return Err(Contradiction("wrong post-import module count".into()));
        }
        let mut count = 0;
        for (i, (before, bytes)) in modules.iter().zip(saved).enumerate() {
            let after = bitcode::read(bytes, Stage::PostImport)
                .map_err(|e| Unsupported(format!("post-import module {i}: {e}")))?;
            if (before.producer, before.source, before.triple) != (after.producer, after.source, after.triple) {
                return Err(Contradiction(format!("wrong post-import module {i}")));
            }
            let allowed = self.reachable(modules, i, &after);
            let original = before.symbols.iter().copied().collect::<BTreeMap<_, _>>();
            let mut seen = BTreeSet::new();
            for (name, binding) in after.symbols {
                if !allowed.contains(name) {
                    return Err(Contradiction(format!("unrelated post-import symbol {name}")));
                }
                let valid = match (binding, self.owners.get(name)) {
                    (Binding::Imported, Some(Owner::Ir(owner, Binding::Strong))) if *owner != i => {
                        count += 1;
                        true
                    }
                    (Binding::Undefined, Some(Owner::Native | Owner::Dynamic)) => true,
                    (Binding::Undefined, Some(Owner::Ir(owner, _))) => i != *owner,
                    (Binding::Strong | Binding::Weak, Some(Owner::Ir(owner, expected))) => {
                        i == *owner && binding == *expected && original.get(name) == Some(&binding)
                    }
                    _ => false,
                };
                if !valid || !seen.insert(name) {
                    return Err(Contradiction(format!("wrong post-import definition {i}:{name}")));
                }
            }
            for &(name, _) in &before.symbols {
                if self.roots.contains(name)
                    && matches!(self.owners.get(name),Some(Owner::Ir(owner,_)) if *owner == i)
                    && !seen.contains(name)
                {
                    return Err(Contradiction(format!("missing post-import definition {i}:{name}")));
                }
            }
        }
        Ok(count)
    }

    pub fn generated(&self, mode: Mode, modules: &[Module<'_>], objects: &[&[u8]]) -> Result<(), Error> {
        let mut definitions = BTreeSet::new();
        let mut external = self
            .owners
            .iter()
            .filter_map(|(&name, &owner)| (owner == Owner::Dynamic).then_some(name))
            .collect::<BTreeSet<_>>();
        for (i, bytes) in objects.iter().enumerate() {
            let object = parse(bytes).map_err(|e| Unsupported(format!("generated object {i}: {e}")))?;
            if object.kind != 1 {
                return Err(Unsupported("expected native compiler object".into()));
            }
            for (row, s) in object.symbols.iter().enumerate().filter(|(_, s)| s.bind != 0) {
                let name = std::str::from_utf8(s.name).map_err(|_| Unsupported("generated symbol name".into()))?;
                let owner = self.owners.get(name).ok_or_else(|| Unsupported(format!("new generated symbol {name}")))?;
                if s.section == 0 {
                    if (s.bind, s.vis, s.size, s.value) != (1, 0, 0, 0) || !matches!(s.kind, 0 | 2) {
                        return Err(Contradiction(format!("wrong native reference to {name}")));
                    }
                    // Without GC or archive extraction, this requires a real
                    // dynamic import. Provider and slot checks follow below.
                    if *owner == Owner::Dynamic
                        && object
                            .relas
                            .iter()
                            .any(|r| r.symbol == row && r.kind == 4 && object.sections[r.section].flags & 6 == 6)
                    {
                        external.remove(name);
                    }
                    continue;
                }
                let selected = match *owner {
                    Owner::Native | Owner::Dynamic => false,
                    Owner::Ir(index, binding) => {
                        (mode == Mode::Full || i == index) && s.bind == if binding == Binding::Weak { 2 } else { 1 }
                    }
                };
                if !selected
                    || !definitions.insert(name)
                    || s.kind != 2
                    || s.vis != 0
                    || s.size == 0
                    || object.sections.get(s.section).is_none_or(|sec| {
                        sec.flags & 6 != 6 || s.value.checked_add(s.size).is_none_or(|end| end > sec.size)
                    })
                {
                    return Err(Contradiction(format!("wrong native definition for {name}")));
                }
            }
            if mode == Mode::Thin {
                let source = modules[i].source.rsplit(|&b| b == b'/').next().unwrap();
                let mut labels = object.symbols.iter().filter(|s| s.kind == 4);
                if labels.next().map(|s| s.name) != Some(source) || labels.next().is_some() {
                    return Err(Contradiction(format!("wrong native definition source in module {i}")));
                }
            }
        }
        if let Some(name) = external.first() {
            return Err(Unsupported(format!("no generated external call for {name}")));
        }
        if let Some(name) = self.roots.difference(&definitions).next() {
            return Err(Contradiction(format!("missing externally visible {name}")));
        }
        Ok(())
    }
}

#[test]
fn transitive_imports_need_the_intermediate_definition() {
    fn module(symbols: Vec<(&str, Binding)>) -> Module<'_> {
        Module { source: b"x", producer: b"LLVM", triple: b"x86_64-pc-linux-gnu", symbols }
    }
    let owner = |i| Owner::Ir(i, Binding::Strong);
    let scope =
        Scope { roots: BTreeSet::new(), owners: BTreeMap::from([("f", owner(1)), ("g", owner(2)), ("h", owner(3))]) };
    let mut modules = [
        module(vec![("f", Binding::Undefined)]),
        module(vec![("f", Binding::Strong), ("g", Binding::Undefined)]),
        module(vec![("g", Binding::Strong)]),
        module(vec![("h", Binding::Strong)]),
    ];
    let mut after = module(vec![("g", Binding::Imported), ("h", Binding::Imported)]);
    assert!(!scope.reachable(&modules, 0, &after).contains("g"));
    after.symbols.push(("f", Binding::Imported));
    let allowed = scope.reachable(&modules, 0, &after);
    assert!(allowed.contains("g"));
    assert!(!allowed.contains("h"));
    modules[1].symbols.push(("other", Binding::Strong));
    assert!(!scope.reachable(&modules, 0, &after).contains("g"));
}

/// All 2^12 declaration graphs without self edges on four labelled modules, each
/// with one strong definition. For each of the eight sets of imports by
/// module 0, compare the checker to a Boolean path matrix. Only imported
/// definitions can be intermediate vertices. Endpoints are declarations
/// and need not themselves have been imported.
#[cfg(all(test, not(kani)))]
#[test]
fn import_eligibility_agrees_with_bounded_transitive_closure() {
    const NAMES: [&str; 4] = ["main", "f", "g", "h"];
    let owners = NAMES.iter().enumerate().map(|(i, &name)| (name, Owner::Ir(i, Binding::Strong))).collect();
    let scope = Scope { roots: BTreeSet::new(), owners };
    let module = |symbols| Module { source: b"x", producer: b"LLVM", triple: b"x86_64-pc-linux-gnu", symbols };
    for edges in 0u16..(1 << 12) {
        let mut next = 0;
        let mut paths = [[false; 4]; 4];
        let modules: [_; 4] = std::array::from_fn(|i| {
            let mut rows = vec![(NAMES[i], Binding::Strong)];
            for (j, &name) in NAMES.iter().enumerate() {
                if i == j {
                    continue;
                }
                if edges & (1 << next) != 0 {
                    rows.push((name, Binding::Undefined));
                    paths[i][j] = true;
                }
                next += 1;
            }
            module(rows)
        });
        for imports in 0u8..8 {
            let mut reachable = paths;
            let mut rows = vec![(NAMES[0], Binding::Strong)];
            for (k, &name) in NAMES.iter().enumerate().skip(1) {
                if imports & (1 << (k - 1)) == 0 {
                    continue;
                }
                rows.push((name, Binding::Imported));
                for from in 0..4 {
                    for to in 0..4 {
                        reachable[from][to] |= reachable[from][k] && reachable[k][to];
                    }
                }
            }
            let actual = scope.reachable(&modules, 0, &module(rows));
            for (j, name) in NAMES.iter().enumerate() {
                assert_eq!(actual.contains(name), j == 0 || reachable[0][j], "{edges:x} {imports:b} {name}");
            }
        }
    }
}
