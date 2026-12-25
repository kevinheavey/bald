//! Whether `--exclude-libs` hides a name that several inputs define, one of an archive that the option names among them.
//!
//! GNU ld hides a name that any input of such an archive defines, even weakly or after another input, unless the
//! definition is in a copy of a COMDAT group that the link drops. LLD hides one that it takes from such an archive.
//! So an edit that adds a definition, takes one away or makes it weak can export a name or hide it, though the image keeps
//! the definition that it has.
use crate::{Eager, Policy};
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_input_order::Order;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::{recorded, stable};
use bald_elf_types::{SHN_UNDEF, STB_LOCAL, STB_WEAK, STT_FUNC};
use bald_input_name::name_key;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

type Key = (u32, u64, u64);

const WEAK: u32 = 1 << 19;
const DEFINED: u32 = 1 << 20;

/// How an object defines a name.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Kind {
    weak: bool,
    /// In a COMDAT group. The cache tells that of an archive's members, `None` of other objects.
    grouped: Option<bool>,
    /// Its visibility keeps it from being exported.
    hidden: bool,
}

impl Kind {
    fn recorded(meta: &GsymMeta) -> Self {
        let weak = meta.flags & WEAK != 0;
        Self {
            weak,
            grouped: (meta.flags & GsymMeta::GROUPED_DEFINITION != 0).then_some(true),
            hidden: matches!(meta.flags >> 17 & 3, 1 | 2),
        }
    }
}

struct Definer {
    key: String,
    excluded: bool,
    kind: Kind,
}

/// The names that `object` defines, of those whose length is `wanted`, each with whether it is of a variable.
fn defined<'o>(
    shelf: &Shelf<'_, '_, '_>,
    object: &'o Object<'_>,
    wanted: &dyn Fn(u32) -> bool,
) -> FxHashMap<Key, (Kind, &'o [u8], bool)> {
    let symbols = object.symbols.iter().enumerate().filter(|(_, s)| s.binding() != STB_LOCAL && s.in_section());
    let named = symbols.map(|(i, s)| (object.symbol_name(i), s)).filter(|(name, _)| wanted(name.len() as u32));
    let kind = |s: &bald_elf_replace_elf::Symbol| {
        let group = object.group_of.get(s.shndx as usize).copied().flatten();
        Kind {
            weak: s.binding() == STB_WEAK,
            grouped: Some(group.is_some_and(|group| object.groups[group].comdat)),
            hidden: matches!(s.visibility(), 1 | 2),
        }
    };
    named.map(|(name, s)| (name_key(shelf.keys, name), (kind(s), name, s.kind() != STT_FUNC))).collect()
}

/// The object that the cache records as `key`.
fn object<'link>(par: &bald_par::Par, shelf: &Shelf<'_, '_, 'link>, key: &str) -> Result<Object<'link>, String> {
    let object = shelf.object(key).and_then(|data| Object::parse(par, data).ok());
    object.ok_or_else(|| format!("{key}, which defines a name of an --exclude-libs archive, is unreadable"))
}

/// What a link does with the names.
struct Link<'a, 'i, 'o, 'l, 'c, 'link> {
    par: &'a bald_par::Par,
    image: &'a Image<'i>,
    shelf: &'a Shelf<'l, 'c, 'link>,
    changed: &'a [Changed<'o>],
    policy: Option<&'a Policy>,
    lld: bool,
    /// Whether the option names the archive that an object is from.
    excluded: Eager<'a>,
}

impl Link<'_, '_, '_, '_, '_, '_> {
    /// The names of which the edit adds a definition, takes one away or changes the kind, or may, each with whether an
    /// excluded object's is among those. The record of an object that a patch laid out does not tell the kinds.
    fn altered(&self) -> Result<FxHashMap<Key, bool>, String> {
        let shelf = self.shelf;
        let mut altered = FxHashMap::default();
        // To GNU ld it matters if a weak definition is a group's now and was not, which the record may not tell.
        let mut unsure: FxHashMap<&[u8], (Key, bool)> = FxHashMap::default();
        for c in self.changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none()) {
            let excluded = (self.excluded)(&c.key);
            let mut alter = |name: Key| *altered.entry(name).or_insert(false) |= excluded;
            let now = defined(shelf, &c.object, &|_| true);
            let mut placed = shelf.state.iter().flat_map(|state| &state.objects);
            let mut before: FxHashMap<Key, Kind> = FxHashMap::default();
            if let Some(record) = placed.find(|object| object.key == c.key && object.present.is_none()) {
                let (hidden, grouped) = (false, None);
                let names = record.names.iter().map(|name| (&name.name, name.weak));
                let names = names.chain(record.spare.iter().map(|name| (name, true)));
                before.extend(names.map(|(name, weak)| (name_key(shelf.keys, name), Kind { weak, grouped, hidden })));
            } else if let Some(entry) = recorded(self.par, shelf.loaded, &c.key) {
                let meta = entry.meta().iter().filter(|meta| meta.flags & DEFINED != 0);
                before.extend(meta.map(|meta| ((meta.len, meta.h, meta.c), Kind::recorded(meta))));
            }
            before.keys().filter(|name| !now.contains_key(*name)).for_each(|name| alter(*name));
            for (name, (kind, spelled, _)) in now {
                match before.get(&name) {
                    Some(was) if was.weak == kind.weak && was.grouped == kind.grouped => {}
                    // (A strong definition that is no group's: the record of an archive's member says as much.)
                    Some(was) if !was.weak && !kind.weak && kind.grouped == Some(false) => {}
                    Some(was) if was.weak && kind.weak && was.grouped.is_none() && kind.grouped == Some(true) => {
                        if !self.lld && !kind.hidden {
                            unsure.entry(spelled).or_insert((name, false)).1 |= excluded;
                        }
                    }
                    _ => alter(name),
                }
            }
        }
        // A copy in a group can only take the archive's away, and so export what the image does not. Most are exported.
        let names: FxHashSet<&[u8]> = unsure.keys().copied().collect();
        let exported = self.image.exports(self.par, &names);
        unsure.retain(|name, _| !exported.contains(*name));
        match self.policy {
            Some(policy) => unsure.retain(|name, _| policy.exports(name, false) || policy.exports(name, true)),
            None if unsure.is_empty() => {}
            None => {
                let names = unsure.keys().map(|name| name.to_vec()).collect();
                let asked = shelf.others.dsos(self.par, &names)?.undefined;
                unsure.retain(|name, _| asked.contains(*name));
            }
        }
        for (name, excluded) in unsure.into_values() {
            *altered.entry(name).or_insert(false) |= excluded;
        }
        Ok(altered)
    }

    /// Every definition of `names` in the link as it is now.
    fn definers(&self, names: &FxHashMap<Key, bool>) -> Result<FxHashMap<Key, Vec<Definer>>, String> {
        let shelf = self.shelf;
        let mut found: FxHashMap<Key, Vec<Definer>> = FxHashMap::default();
        let mut newer: FxHashSet<&str> = FxHashSet::default();
        let mut note = |key: &str, kinds: &mut dyn Iterator<Item = (Key, Kind)>| {
            let excluded = (self.excluded)(key);
            for (name, kind) in kinds.filter(|(name, _)| names.contains_key(name)) {
                found.entry(name).or_default().push(Definer { key: key.to_owned(), excluded, kind });
            }
        };
        for c in self.changed {
            newer.insert(&c.key);
            let defined = defined(shelf, &c.object, &|_| true);
            note(&c.key, &mut defined.into_iter().map(|(name, (kind, ..))| (name, kind)));
        }
        for record in shelf.state.iter().flat_map(|state| &state.objects).filter(|object| object.present.is_none()) {
            let mut held = record.names.iter().map(|name| &name.name).chain(&record.spare);
            if newer.insert(&record.key) && held.any(|name| names.contains_key(&name_key(shelf.keys, name))) {
                let object = object(self.par, shelf, &record.key)?;
                let defined = defined(shelf, &object, &|_| true);
                note(&record.key, &mut defined.into_iter().map(|(name, (kind, ..))| (name, kind)));
            }
        }
        let entries: Vec<_> = shelf.loaded.index.iter().collect();
        let recorded: Vec<(&str, Vec<(Key, Kind)>)> = (self.par.into_iter(entries))
            .filter_map(|(path, entry)| {
                let meta = entry.meta().iter().filter(|meta| meta.flags & DEFINED != 0);
                let of = meta.map(|meta| ((meta.len, meta.h, meta.c), Kind::recorded(meta)));
                let kinds: Vec<(Key, Kind)> = of.filter(|(name, _)| names.contains_key(name)).collect();
                (!kinds.is_empty()).then_some((std::str::from_utf8(path).ok()?, kinds))
            })
            .collect();
        for (path, kinds) in recorded {
            if !newer.contains(stable(path).as_str()) {
                note(path, &mut kinds.into_iter());
            }
        }
        Ok(found)
    }

    /// Whether a full link hides the name that `all` define.
    fn hides(&self, order: &Order<'_, '_, '_, '_>, name: Key, all: &[Definer]) -> Result<bool, String> {
        if all.iter().all(|definer| definer.excluded == all[0].excluded) {
            return Ok(all.first().is_some_and(|definer| definer.excluded));
        }
        // An object is read only where its record does not say, and only until one decides.
        let grouped = |definer: &Definer| match definer.kind.grouped {
            Some(grouped) => Ok(grouped),
            None => {
                let object = object(self.par, self.shelf, &definer.key)?;
                let defined = defined(self.shelf, &object, &|len| len == name.0);
                Ok::<_, String>(defined.get(&name).is_some_and(|(kind, ..)| kind.grouped == Some(true)))
            }
        };
        let before = |a: &Definer, b: &Definer| {
            let untold = || format!("{} or {}, which --exclude-libs tells apart, can come first", a.key, b.key);
            order.before(&a.key, &b.key).ok_or_else(untold)
        };
        let strong = self.lld && all.iter().any(|definer| !definer.kind.weak);
        let mut first: Option<&Definer> = None;
        for definer in all.iter().filter(|definer| definer.excluded && !(strong && definer.kind.weak)) {
            if !self.lld && !grouped(definer)? {
                return Ok(true);
            }
            if first.map_or(Ok(true), |first| before(definer, first))? {
                first = Some(definer);
            }
        }
        let Some(first) = first else { return Ok(false) };
        for definer in all.iter().filter(|definer| !definer.excluded && !(strong && definer.kind.weak)) {
            if before(definer, first)? && (self.lld || grouped(definer)?) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Fail if a full link would hide a name that the image exports, or export one that it hides, because of a definition that
/// an edit changes.
pub(crate) fn check(
    (par, image, shelf): (&bald_par::Par, &Image<'_>, &Shelf<'_, '_, '_>),
    changed: &[Changed<'_>],
    policy: Option<&Policy>,
    (lld, excluded): (bool, Eager<'_>),
) -> Result<(), String> {
    let link = Link { par, image, shelf, changed, policy, lld, excluded };
    let altered = link.altered()?;
    if altered.is_empty() {
        return Ok(());
    }
    let mut found = link.definers(&altered)?;
    // Only an excluded definition that is there, or goes, hides a name.
    found.retain(|name, all| altered[name] || all.iter().any(|definer| definer.excluded));
    if found.is_empty() {
        return Ok(());
    }
    let (Some(table), Some(symbols)) = (image.symtab, image.symbols(par)) else {
        return Err("the image's names are not told".into());
    };
    let lengths: FxHashSet<u32> = found.keys().map(|name| name.0).collect();
    let held: FxHashMap<&[u8], (Key, bool)> = (par.iter(symbols))
        .filter(|symbol| symbol.shndx != u32::from(SHN_UNDEF))
        .filter_map(|symbol| {
            let name = image.elf.symbol_name(table, *symbol)?;
            let key = lengths.contains(&(name.len() as u32)).then(|| name_key(shelf.keys, name))?;
            found.contains_key(&key).then_some((name, (key, symbol.kind() != STT_FUNC)))
        })
        .collect();
    let exported = image.exports(par, &held.keys().copied().collect());
    let order = Order::new(par, shelf);
    let mut asked = Vec::new();
    let mut exports = |name: &[u8], data: bool| match policy {
        Some(policy) if policy.exports(name, data) => {
            Err(format!("--exclude-libs hides {} no longer", String::from_utf8_lossy(name)))
        }
        // Without a policy that exports it, a name is exported for a shared library that asks for it.
        Some(_) | None => {
            asked.push(name.to_vec());
            Ok(())
        }
    };
    let visible = |all: &[Definer]| !all.iter().any(|definer| definer.kind.hidden);
    for (&name, &(key, data)) in &held {
        let all = &found[&key];
        match (exported.contains(name), link.hides(&order, key, all)?) {
            (true, true) => return Err(format!("--exclude-libs hides {} now", String::from_utf8_lossy(name))),
            (false, false) if visible(all) => exports(name, data)?,
            (true, false) | (false, _) => {}
        }
    }
    // One that was hidden and unused can have been collected. A full link that exports it keeps it.
    let there: FxHashSet<Key> = held.values().map(|&(key, _)| key).collect();
    for (key, all) in found.iter().filter(|(key, all)| !there.contains(*key) && altered[*key] && visible(all)) {
        let edited = |definer: &&Definer| changed.iter().any(|c| c.key == definer.key);
        let Some(definer) = all.iter().find(|definer| !definer.excluded && !edited(definer)) else { continue };
        if !link.hides(&order, *key, all)? {
            let object = object(par, shelf, &definer.key)?;
            if let Some(&(_, name, data)) = defined(shelf, &object, &|len| len == key.0).get(key) {
                exports(name, data)?;
            }
        }
    }
    shelf.others.none_withheld(par, asked)
}
