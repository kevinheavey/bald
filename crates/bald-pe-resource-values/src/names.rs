use std::collections::BTreeMap;

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub enum Name {
    String(Vec<u16>),
    Id(u32),
}

#[derive(Default)]
pub struct EncounterOrder {
    types: BTreeMap<Name, usize>,
    names: BTreeMap<Name, BTreeMap<Name, usize>>,
    next: usize,
}
impl EncounterOrder {
    pub fn note(&mut self, typ: &Name, name: &Name) {
        if matches!(typ, Name::String(_)) && !self.types.contains_key(typ) {
            self.types.insert(typ.clone(), self.next);
            self.next += 1;
        }
        if matches!(name, Name::String(_)) {
            let names = self.names.entry(typ.clone()).or_default();
            if !names.contains_key(name) {
                names.insert(name.clone(), self.next);
                self.next += 1;
            }
        }
    }
    pub fn type_at(&self, typ: &Name) -> usize {
        self.types.get(typ).copied().unwrap_or(0)
    }
    pub fn name_at(&self, typ: &Name, name: &Name) -> usize {
        self.names.get(typ).and_then(|names| names.get(name)).copied().unwrap_or(0)
    }
}

/// The names GNU ld keeps in one directory, by their lowercase spelling.
#[derive(Default)]
pub struct GnuNames(BTreeMap<Vec<u32>, Name>);
impl GnuNames {
    /// The name GNU ld merges `name` into: an earlier one that differs only
    /// in case, as its order compares them, or `name` itself.
    pub fn merged(&mut self, name: Name) -> Name {
        let Name::String(units) = &name else { return name };
        self.0.entry(crate::strings::lowercase(units).collect()).or_insert(name).clone()
    }
}

pub fn ordered<T>(names: &BTreeMap<Name, T>, gnu: bool) -> Vec<(&Name, &T)> {
    let mut names: Vec<_> = names.iter().collect();
    if gnu {
        names.sort_by(|(left, _), (right, _)| match (left, right) {
            (Name::String(left), Name::String(right)) => crate::strings::compare_names(left, right),
            _ => left.cmp(right),
        });
    }
    names
}
