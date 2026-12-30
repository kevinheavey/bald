//! How the walk that collects unused sections of a PE link finds what a name leads to.
use bald_pe_gc_definitions::Definitions;
use bald_pe_write_types::InputSectionRef;
use rustc_hash::FxHashMap;

/// The tables that the walk finds sections by name in.
pub struct Bindings<'a, 'imports> {
    pub definitions: Definitions<'a>,
    pub weak: FxHashMap<&'a [u8], &'a [u8]>,
    pub alternate: FxHashMap<&'a [u8], &'a [u8]>,
    /// Each import, and whether it defines the plain name as well as
    /// `__imp_X`: a data import does not.
    pub imports: FxHashMap<&'imports [u8], bool>,
    /// Each object's symbols' name IDs, where it has them.
    pub symbol_ids: Vec<Option<&'a [u32]>>,
    pub ends: bald_pe_names::chains::Ends<Option<InputSectionRef>>,
}

impl Bindings<'_, '_> {
    /// `resolve` for the name with `id` in the link's name table, if given:
    /// by that first, which finds the definition `resolve` would.
    #[inline]
    pub fn resolve_at<'n>(&self, id: Option<usize>, name: impl Fn() -> &'n [u8]) -> Option<InputSectionRef> {
        match id.and_then(|id| self.definitions.names.get_at(Some(id), || b"")) {
            Some(definition) => self.definitions.section(definition),
            None => self.resolve(name()),
        }
    }
    /// The section that `name` leads to, if any.
    #[inline]
    pub fn resolve(&self, name: &[u8]) -> Option<InputSectionRef> {
        let aliases = || self.weak.keys().chain(self.alternate.keys()).copied();
        self.ends.follow(name, None, |name| self.step(name), aliases)
    }
    /// The name `name` leads to, or the section it resolves to.
    fn step<'s>(&'s self, name: &'s [u8]) -> Result<&'s [u8], Option<InputSectionRef>> {
        if let Some(&target) = self.definitions.names.get(name) {
            return Err(self.definitions.section(&target));
        }
        if let Some(&fallback) = self.weak.get(name) {
            return Ok(fallback);
        }
        let imported = match name.strip_prefix(b"__imp_") {
            Some(plain) => self.imports.contains_key(plain),
            None => self.imports.get(name) == Some(&true),
        };
        if imported {
            return Err(None);
        }
        // lld-link's local import: `__imp_X` that nothing imports is a
        // pointer to the link's own X.
        self.alternate.get(name).copied().or_else(|| name.strip_prefix(b"__imp_")).ok_or(None)
    }
}

/// Leave out the fallbacks of `__imp_` names that lead to no `known` name.
pub fn drop_dead_pointers<'a>(alternate: &mut FxHashMap<&'a [u8], &'a [u8]>, known: impl Fn(&[u8]) -> bool) {
    // The names passed, and whether each leads to one that is known.
    let mut ends = FxHashMap::default();
    let step = |name| if known(name) { Err(true) } else { alternate.get(name).copied().ok_or(false) };
    let mut dead = Vec::new();
    for (&name, &target) in alternate.iter() {
        if name.starts_with(b"__imp_") && !bald_pe_names::chains::end(&mut ends, target, false, step) {
            dead.push(name);
        }
    }
    for name in dead {
        alternate.remove(name);
    }
}

/// Whether something defines `name`, an import record included, which counts
/// for `__imp_X` and X.
pub fn is_known(
    name: &[u8],
    definitions: &Definitions<'_>,
    weak: &FxHashMap<&[u8], &[u8]>,
    imports: &FxHashMap<&[u8], bool>,
) -> bool {
    let import = name.strip_prefix(b"__imp_").unwrap_or(name);
    definitions.names.contains_key(name) || weak.contains_key(name) || imports.contains_key(import)
}

/// The names of these imports, each with whether one of them is code.
pub fn imported<'n>(records: impl Iterator<Item = (&'n [u8], bool)>) -> FxHashMap<&'n [u8], bool> {
    let mut imports = FxHashMap::default();
    for (name, code) in records {
        *imports.entry(name).or_insert(false) |= code;
    }
    imports
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_pe_gc_definitions::Definition;
    use bald_pe_names::names::{IdItem, NONE};

    fn item(name: &[u8], value: Definition) -> IdItem<'_, Definition> {
        IdItem { name, id: NONE, value }
    }

    #[test]
    fn dead_pointers_are_those_that_a_walk_from_each_finds_dead() {
        let mut state = 1u32;
        let mut random = |below: usize| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) as usize % below
        };
        for case in 0..500 {
            let count = 2 + random(30);
            let names: Vec<Vec<u8>> = (0..count)
                .map(|at| format!("{}{at}", if random(3) == 0 { "x" } else { "__imp_" }).into_bytes())
                .collect();
            let is_known: Vec<bool> = (0..count).map(|_| random(1 + case % 12) == 1).collect();
            let known = |name: &[u8]| names.iter().position(|other| other == name).is_some_and(|at| is_known[at]);
            let alternate: FxHashMap<&[u8], &[u8]> =
                (0..count).map(|_| (&names[random(count)][..], &names[random(count)][..])).collect();
            let mut each = alternate.clone();
            let next = |name: &&[u8]| alternate.get(*name).copied();
            each.retain(|name, _| {
                let mut walk = std::iter::successors(next(name), next).take(alternate.len());
                !name.starts_with(b"__imp_") || walk.any(known)
            });
            let mut once = alternate.clone();
            drop_dead_pointers(&mut once, known);
            assert_eq!(once, each);
        }
    }

    #[test]
    fn a_long_chain_of_pointers_is_followed_once() {
        let names: Vec<Vec<u8>> = (0..200_000).map(|at| format!("__imp_{at}").into_bytes()).collect();
        let mut chain: FxHashMap<&[u8], &[u8]> = names.windows(2).map(|pair| (&pair[0][..], &pair[1][..])).collect();
        drop_dead_pointers(&mut chain, |name| name == names[150_000]);
        assert_eq!(chain.len(), 150_000);
        drop_dead_pointers(&mut chain, |_| false);
        assert!(chain.is_empty());
    }

    #[test]
    fn alias_roots_follow_resolution_precedence_and_terminate_cycles() {
        let target = InputSectionRef::from_indices_unchecked(2, 3);
        let other = InputSectionRef::from_indices_unchecked(4, 5);
        let mut bindings = Bindings {
            definitions: bald_test_support_par::par(|par| {
                Definitions::from_groups(
                    par,
                    vec![vec![
                        item(b"target", Definition::Section(target, 0)),
                        item(b"other", Definition::Section(other, 0)),
                    ]],
                    None,
                )
            }),
            weak: [(b"alias".as_slice(), b"target".as_slice())].into_iter().collect(),
            alternate: [(b"alias".as_slice(), b"other".as_slice()), (b"import".as_slice(), b"target".as_slice())]
                .into_iter()
                .collect(),
            imports: [(b"import".as_slice(), true)].into_iter().collect(),
            symbol_ids: Vec::new(),
            ends: Default::default(),
        };
        assert_eq!(bindings.resolve(b"alias"), Some(target));
        assert_eq!(bindings.resolve(b"import"), None);
        // A data import defines only `__imp_import`.
        bindings.imports.insert(b"import", false);
        assert_eq!(bindings.resolve(b"import"), Some(target));
        assert_eq!(bindings.resolve(b"__imp_import"), None);
        bindings.definitions = bald_test_support_par::par(|par| {
            Definitions::from_groups(
                par,
                vec![vec![
                    item(b"target", Definition::Section(target, 0)),
                    item(b"other", Definition::Section(other, 0)),
                    item(b"alias", Definition::Section(other, 0)),
                ]],
                None,
            )
        });
        assert_eq!(bindings.resolve(b"alias"), Some(other));
        let names: Vec<_> = (0..20_000).map(|at| format!("alias{at}").into_bytes()).collect();
        bindings.alternate.extend(names.windows(2).map(|pair| (pair[0].as_slice(), pair[1].as_slice())));
        bindings.alternate.insert(&names[19_999], b"__imp_alias");
        assert!(names.iter().all(|name| bindings.resolve(name) == Some(other)));
        bindings.ends = Default::default();
        bindings.alternate.insert(b"cycle1", b"cycle2");
        bindings.alternate.insert(b"cycle2", b"cycle1");
        bindings.alternate.insert(b"cycle", b"__imp_cycle");
        assert_eq!(bindings.resolve(b"cycle1"), None);
        assert_eq!(bindings.resolve(b"cycle"), None);
        assert_eq!(bindings.resolve(b"__imp___imp_target"), Some(target));
    }
}
