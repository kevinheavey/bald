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
