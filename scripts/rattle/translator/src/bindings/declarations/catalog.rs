//! Assign one Rattle import to each promoted C signature. The Rust
//! control keeps exactly one variadic declaration for each symbol.
use super::*;

impl Entry {
    fn compatible(&self, other: &Self) -> bool {
        match (&self.variadic, &other.variadic) {
            (Some(a), Some(b)) => {
                self.modules == other.modules
                    && self.symbol == other.symbol
                    && a.rust_item == b.rust_item
                    && a.fixed == b.fixed
                    && (a.promoted != b.promoted || self == other)
            }
            _ => self == other,
        }
    }

    fn linked(&self, original: &str, alias: &str) -> Result<Self> {
        identifier(alias)?;
        let mut entry = self.clone();
        let declaration = format!("pub fn {original}(");
        let v = entry.variadic.as_mut().context("only a variadic symbol can have several imports")?;
        ensure!(v.link_name.is_none() && entry.item.matches(&declaration).count() == 1, "invalid C declaration");
        entry.item = entry.item.replace(&declaration, &format!("#[link_name = \"{original}\"] pub fn {alias}("));
        v.rust_item = format!("pub use self::{original} as {alias};");
        v.link_name = Some(original.into());
        Ok(entry)
    }
}

// A named-field struct has no constructor in the value namespace.
// A direct C function can share its spelling. The report needs two
// distinct keys even when both are defined in the same module. The
// prefix cannot occur inside the checked Rust identifiers.
const TYPE_KEY: &str = "type::";

pub(super) fn source_name(key: &str) -> &str {
    key.strip_prefix(TYPE_KEY).unwrap_or(key)
}

pub(crate) fn conflicts<'a>(requests: impl IntoIterator<Item = &'a Request>) -> BTreeSet<String> {
    let mut collisions = BTreeSet::new();
    let mut seen = BTreeMap::<(&str, bool), &Entry>::new();
    for (key, entry) in requests.into_iter().flatten() {
        if let Some(prior) = seen.insert((&key.name, key.record), entry)
            && !prior.compatible(entry)
        {
            collisions.insert(key.name.clone());
        }
    }
    for (&(name, record), value) in &seen {
        if !record && seen.contains_key(&(name, true)) && (value.symbol.is_none() || value.variadic.is_some()) {
            collisions.insert(name.to_owned());
        }
    }
    collisions
}

pub(crate) struct Catalog {
    pub items: Entries,
    names: BTreeMap<Shape, String>,
}

impl Catalog {
    pub fn new<'a>(requests: impl IntoIterator<Item = &'a Request>) -> Result<Self> {
        let mut unique = Request::new();
        for (key, entry) in requests.into_iter().flatten() {
            if let Some(prior) = unique.insert(key.clone(), entry.clone()) {
                ensure!(prior == *entry, "inconsistent C declaration of {}", key.name);
            }
        }
        ensure!(conflicts([&unique]).is_empty(), "incompatible C declarations");
        let values = unique.keys().filter(|key| !key.record).map(|k| k.name.clone()).collect::<BTreeSet<_>>();
        let mut count = BTreeMap::<String, usize>::new();
        let mut names = BTreeMap::new();
        let mut items = Entries::new();
        for (key, entry) in unique {
            let symbol = &key.name;
            if key.record {
                let name = if values.contains(symbol) { format!("{TYPE_KEY}{symbol}") } else { symbol.clone() };
                ensure!(items.insert(name.clone(), entry).is_none(), "generated import collides with {name}");
                names.insert(key, name);
                continue;
            }
            let ordinal = count.entry(symbol.clone()).or_default();
            let (name, item) = if *ordinal == 0 {
                (symbol.clone(), entry)
            } else {
                let alias = format!("{symbol}_rattle_va_{ordinal}");
                let item = entry.linked(symbol, &alias)?;
                (alias, item)
            };
            *ordinal += 1;
            ensure!(items.insert(name.clone(), item).is_none(), "generated import collides with {name}");
            names.insert(key, name);
        }
        Ok(Self { items, names })
    }

    pub fn uses(&self, request: &Request) -> BTreeSet<&str> {
        request.keys().map(|key| self.names[key].as_str()).collect()
    }

    pub fn aliases(&self, request: &Request) -> Aliases {
        request
            .keys()
            .filter_map(|key| {
                let args = key.promoted.as_ref()?;
                let alias = &self.names[key];
                (key.name != *alias).then(|| ((key.name.clone(), args.join(",")), alias.clone()))
            })
            .collect()
    }
}
