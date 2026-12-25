//! Weak names nothing defines, which GNU ld binds by all the references to them that an executable has.
//!
//! Where code of a position-dependent executable takes the address, the name is zero for every object: also where one
//! loads it through the GOT. In an x86 PIE a word of data leaves it at zero, unless an object loads it through the GOT
//! or calls it: then the loader binds the word too. So an edit can change what an object it did not touch reads.
use bald_elf_replace::Changed;
use bald_elf_replace_arch::Machine;
use bald_elf_replace_elf::Symbol;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::stable;
use bald_elf_types::{SHF_ALLOC, SHN_UNDEF, STB_WEAK};
use bald_input_name::name_key;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A name as the cache keeps it.
type Key = (u32, u64, u64);

/// How code and data refer to a name.
#[derive(Clone, Copy, Default)]
struct Uses {
    /// Through the GOT, or by a call.
    loaded: bool,
    /// Code takes the address itself.
    direct: bool,
    /// In another form: a word of data.
    word: bool,
}

impl Uses {
    fn and(self, other: Self) -> Self {
        Self { loaded: self.loaded || other.loaded, direct: self.direct || other.direct, word: self.word || other.word }
    }
}

fn weakly_undefined(symbol: &Symbol) -> bool {
    symbol.shndx == u32::from(SHN_UNDEF) && symbol.binding() == STB_WEAK && symbol.visibility() == 0
}

/// How the sections of `object` that `kept` takes refer to each of `names`.
fn uses(
    par: &bald_par::Par,
    image: &Image<'_>,
    machine: Machine,
    object: &Object<'_>,
    names: &dyn Fn(&[u8]) -> Option<Key>,
    kept: &dyn Fn(usize) -> bool,
) -> FxHashMap<Key, Uses> {
    let named = |(i, symbol): (usize, &Symbol)| {
        (symbol.shndx == u32::from(SHN_UNDEF)).then(|| Some((i as u32, names(object.symbol_name(i))?))).flatten()
    };
    let symbols: FxHashMap<u32, Key> = object.symbols.iter().enumerate().filter_map(named).collect();
    let mut found: FxHashMap<Key, Uses> = FxHashMap::default();
    if symbols.is_empty() {
        return found;
    }
    let loaded = |&section: &usize| object.elf.sections[section].flags & SHF_ALLOC != 0 && kept(section);
    for section in (0..object.elf.sections.len()).filter(loaded) {
        for rela in object.applied_relocations_of(par, section, image.tls_calls).iter() {
            let Some(key) = symbols.get(&rela.sym) else { continue };
            let uses = found.entry(*key).or_default();
            if machine.loader_bound(rela.kind) {
                uses.loaded = true;
            } else if machine.reads_directly(rela.kind, false) {
                uses.direct = true;
            } else {
                uses.word = true;
            }
        }
    }
    found
}

/// Fail where a full link of the edited objects binds such a name otherwise than the image does, or than the patch
/// would, for an object the edit left alone. The image is an executable, linked as GNU ld does.
pub fn check(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
) -> Result<(), String> {
    let Some(table) = image.dynsym else { return Ok(()) };
    let machine = image.machine.ok_or("the image's machine is not re-placed")?;
    let pie = image.pie;
    if pie && machine != Machine::X86_64 {
        return Ok(());
    }
    let key = |name: &[u8]| name_key(shelf.keys, name);
    let whole = || changed.iter().filter(|c| c.old.present.is_none());
    let placed: FxHashMap<&str, &bald_elf_replace_state::Object> =
        shelf.state.iter().flat_map(|state| &state.objects).map(|object| (object.key.as_str(), object)).collect();
    // The names the edited objects refer to weakly, or did.
    let mut names: FxHashSet<Key> = FxHashSet::default();
    for c in whole() {
        let weak = c.object.symbols.iter().enumerate().filter(|(_, symbol)| weakly_undefined(symbol));
        names.extend(weak.map(|(i, _)| key(c.object.symbol_name(i))));
        if let Some(object) = placed.get(c.key.as_str()) {
            names.extend(object.weak_undefined.iter().map(|name| key(name)));
        } else if let Some(entry) = bald_elf_replace_old::recorded(par, shelf.loaded, &c.key) {
            let weak = |meta: &&GsymMeta| meta.flags & (1 << 19 | 1 << 20) == 1 << 19;
            names.extend(entry.meta().iter().filter(weak).map(|meta| (meta.len, meta.h, meta.c)));
        }
    }
    if names.is_empty() {
        return Ok(());
    }
    // Those the image leaves to the loader. (One with a version is a library's.)
    let mut left: FxHashSet<Key> = FxHashSet::default();
    let symbols = image.elf.symbols(par, table).ok_or("the image's .dynsym is malformed")?;
    for (index, symbol) in (0..).zip(&symbols).skip(1).filter(|(_, symbol)| weakly_undefined(symbol)) {
        let key = key(image.elf.symbol_name(table, *symbol).unwrap_or_default());
        if image.import_version(index)?.is_some() {
            names.remove(&key);
        }
        left.insert(key);
    }
    let wanted = |names: &FxHashSet<Key>, name: &[u8]| Some(key(name)).filter(|key| names.contains(key));
    let mut now: FxHashMap<Key, Uses> = FxHashMap::default();
    for c in whole() {
        for (key, uses) in uses(par, image, machine, &c.object, &|name| wanted(&names, name), &|_| true) {
            let all = now.entry(key).or_default();
            *all = all.and(uses);
        }
    }
    // What the edited objects do tells most names bound as before, or refused elsewhere.
    names.retain(|key| {
        let uses = now.get(key).copied().unwrap_or_default();
        if pie { uses.loaded != left.contains(key) } else { !left.contains(key) && !uses.direct }
    });
    if names.is_empty() {
        return Ok(());
    }
    // The records tell which other objects refer to them, and which names have a definition.
    let edited: FxHashSet<&str> = whole().map(|c| c.key.as_str()).collect();
    let entries: Vec<_> = shelf.loaded.index.iter().collect();
    let has = |names: &FxHashSet<Key>, meta: &GsymMeta| names.contains(&(meta.len, meta.h, meta.c));
    let defined: Vec<Key> = (par.iter(&entries))
        .flat_map_iter(|(_, entry)| entry.meta().iter().filter(|meta| meta.flags & 1 << 20 != 0 && has(&names, meta)))
        .map(|meta| (meta.len, meta.h, meta.c))
        .collect();
    for key in defined {
        names.remove(&key);
    }
    for object in placed.values() {
        for name in object.names.iter().map(|name| &name.name).chain(&object.spare) {
            names.remove(&key(name));
        }
    }
    for c in changed {
        for (i, _) in c.object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.in_section()) {
            names.remove(&key(c.object.symbol_name(i)));
        }
    }
    if names.is_empty() {
        return Ok(());
    }
    let mut users: FxHashSet<String> = par
        .iter(&entries)
        .filter(|(_, entry)| entry.meta().is_empty() || entry.meta().iter().any(|meta| has(&names, meta)))
        .filter_map(|(path, _)| Some(stable(std::str::from_utf8(path).ok()?)))
        .collect();
    let refers =
        |object: &bald_elf_replace_state::Object| object.undefined.iter().any(|name| names.contains(&key(name)));
    users.extend(placed.values().filter(|object| refers(object)).map(|object| object.key.clone()));
    users.retain(|key| !edited.contains(key.as_str()));
    let mut others: FxHashMap<Key, Uses> = FxHashMap::default();
    let mut unsure: FxHashSet<Key> = FxHashSet::default();
    for (user, data) in shelf.keyed(par, &users) {
        let object = Object::parse(par, data)?;
        let added = changed.iter().any(|c| c.key == user);
        let kept = super::kept_sections(par, shelf, &user);
        let of = |kept: &dyn Fn(usize) -> bool| uses(par, image, machine, &object, &|name| wanted(&names, name), kept);
        for (key, uses) in of(&|section| kept.contains(&section)) {
            let all = others.entry(key).or_default();
            *all = all.and(uses);
        }
        // The patch adds some of its other sections.
        if added {
            unsure.extend(of(&|section| !kept.contains(&section)).into_keys());
        }
    }
    let wrong = |key: &Key| {
        let (now, others) = (now.get(key).copied().unwrap_or_default(), others.get(key).copied().unwrap_or_default());
        unsure.contains(key)
            || if !pie {
                if others.direct { now.loaded } else { others.loaded }
            } else if now.loaded {
                others.word
            } else {
                !others.loaded && (others.word || now.word)
            }
    };
    if names.iter().any(wrong) {
        return Err("the edit changes how the link binds a weak reference nothing defines".into());
    }
    Ok(())
}
