//! Recompute membership of unchanged positional regular archives. With a
//! unique provider for each name, its extraction is a least fixed point:
//! every strong demand of every selected object participates before GC.
mod membership;
use super::{Image, Object, Population, Shelf, analyze, ordinary};
use bald_elf_replace::Changed;
use bald_elf_replace_old::stable;
use bald_elf_replace_plan::Old;
use bald_elf_types::{STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, STT_NOTYPE, STT_OBJECT};
use rustc_hash::{FxHashMap, FxHashSet};

pub struct Selection<'a> {
    population: Population<'a>,
    selected: Vec<String>,
    added: Vec<(String, &'a [u8])>,
    retired: Vec<(String, &'a [u8])>,
    definitions: FxHashSet<&'a [u8]>,
    rebound: FxHashMap<&'a [u8], bald_elf_replace_plan::WeakBinding>,
}

type Files<'a> = Vec<(String, Object<'a>)>;

struct Symbols<'a> {
    defined: Vec<&'a [u8]>,
    requested: Vec<&'a [u8]>,
    weak_references: Vec<&'a [u8]>,
}
fn symbols<'a>(object: &Object<'a>) -> Option<Symbols<'a>> {
    let mut defined = Vec::new();
    let mut requested = Vec::new();
    let mut weak_references = Vec::new();
    if !ordinary(object) {
        return None;
    }
    for (i, s) in object.symbols.iter().enumerate().filter(|(_, s)| s.binding() != STB_LOCAL) {
        let name = object.symbol_name(i);
        if !matches!(s.binding(), STB_GLOBAL | STB_WEAK)
            || s.visibility() != 0
            || !matches!(s.kind(), STT_NOTYPE | STT_FUNC | STT_OBJECT)
            || name.is_empty()
            || name.contains(&b'@')
            || name.starts_with(b"__start_")
            || name.starts_with(b"__stop_")
        {
            return None;
        }
        if s.shndx == 0 {
            if s.binding() == STB_WEAK {
                if s.kind() != STT_NOTYPE || s.size != 0 {
                    return None;
                }
                weak_references.push(name);
            } else {
                requested.push(name);
            }
        } else if s.in_section() && !object.ignored_by_patch(s.shndx as usize) {
            defined.push(name);
        } else {
            return None;
        }
    }
    Some(Symbols { defined, requested, weak_references })
}

fn members<'a>(archive: &str, bytes: &'a [u8]) -> Option<Files<'a>> {
    let mut index = FxHashMap::default();
    for (name, offset) in bald_ar::gnu_symbols(bytes)? {
        if index.insert(name, offset).is_some() {
            return None;
        }
    }
    // gnu_symbols stops at an incomplete row. Only a complete index can
    // certify that every member is discoverable by all its definitions.
    let header = bald_ar::Header::at(bytes, bald_ar::ARCHIVE_MAGIC.len()).ok()?;
    let at = header.body_start();
    let declared = if header.name_field().starts_with(b"/SYM64/") {
        u64::from_be_bytes(bytes.get(at..at + 8)?.try_into().ok()?)
    } else {
        u64::from(u32::from_be_bytes(bytes.get(at..at + 4)?.try_into().ok()?))
    };
    if index.len() as u64 != declared {
        return None;
    }
    let mut names = FxHashSet::default();
    let mut members = Vec::new();
    let mut at = bald_ar::ARCHIVE_MAGIC.len();
    let mut long = &[][..];
    while at < bytes.len() {
        let entry = bald_ar::Header::at(bytes, at).ok()?.regular_member(bytes, &mut long)?;
        if let Some(name) = entry.name {
            let name = std::str::from_utf8(name).ok()?;
            if name.is_empty() || name.contains(['(', ')']) || !names.insert(name) {
                return None;
            }
            let key = format!("{archive}({name})");
            if stable(&key) != key {
                return None;
            }
            let object = Object::parse(entry.data).ok()?;
            if symbols(&object)?.defined.iter().any(|name| index.remove(name) != Some(at)) {
                return None;
            }
            members.push((key, object));
        }
        at = entry.next;
    }
    (index.is_empty() && at == bytes.len()).then_some(members)
}

pub enum Outcome<'a> {
    Selected(Selection<'a>),
    MissedEarlierArchive,
}

pub fn read<'a>(
    image: &Image<'_>,
    shelf: &'a Shelf<'_, '_, '_>,
    changed: &[Changed<'a>],
    required: &FxHashSet<Vec<u8>>,
    hooks: [bool; 2],
) -> Option<Outcome<'a>> {
    if image.pie
        || image.dynamic.is_some()
        || image.symtab.is_none()
        || image.dynsym.is_some()
        || shelf.state.is_some_and(|s| s.shared_ownership)
        || shelf.others.changes.cache.rename.is_some()
        || shelf.others.changes.churn.is_some()
        || shelf.others.changes.files.iter().any(|c| c.data.starts_with(b"!<arch>\n"))
    {
        return None;
    }
    let previous = shelf.state.and_then(|s| s.selected_members.as_deref());
    if !shelf.order.keys().any(|p| p.ends_with(".a")) {
        return None;
    }
    let paths = shelf.others.noted()?;
    if paths.len() != shelf.order.len()
        || !paths.iter().all(|p| {
            shelf.order.contains_key(*p)
                && !p.contains(['(', ')'])
                && stable(p) == *p
                && shelf.loaded.index.contains_key(p.as_bytes())
        })
    {
        return None;
    }
    if changed.iter().any(|c| !paths.contains(c.key.as_str()) || c.key.ends_with(".a")) {
        return None;
    }
    let mut remaining =
        bald_performance_policy::fast_relink::PRODUCTION.replace_sooner_bytes(image.elf.data.len() as u64, false);
    let mut all = Vec::new();
    let mut archived = Vec::new();
    let mut positions = Vec::new();
    let mut member_positions = Vec::new();
    let mut ordered: Vec<_> = paths.iter().copied().collect();
    ordered.sort_unstable_by_key(|p| shelf.order[*p]);
    for path in ordered {
        let data = match changed.iter().find(|c| c.key == path) {
            Some(c) => c.object.elf.data,
            None => shelf.others.mapped(path).1?,
        };
        remaining = remaining.checked_sub(data.len() as u64)?;
        if path.ends_with(".a") {
            if !data.starts_with(bald_ar::ARCHIVE_MAGIC) {
                return None;
            }
            let files = members(path, data)?;
            member_positions.extend(std::iter::repeat_n(shelf.order[path], files.len()));
            archived.extend(files);
        } else {
            all.push((path.to_owned(), Object::parse(data).ok()?));
            positions.push(shelf.order[path]);
        }
    }
    let direct = all.len();
    let positional = !shelf.context.lld()
        && member_positions.first().is_some_and(|first| {
            member_positions.last() != Some(first) || positions.last().is_some_and(|last| last > first)
        });
    positions.extend(member_positions);
    all.extend(archived);
    let mut providers = FxHashMap::default();
    let mut outgoing = Vec::new();
    let mut weak = Vec::new();
    for (i, (_, object)) in all.iter().enumerate() {
        let symbols = symbols(object)?;
        if symbols.defined.iter().any(|&name| providers.insert(name, i).is_some()) {
            return None;
        }
        outgoing.push(symbols.requested);
        weak.extend(symbols.weak_references.into_iter().map(|name| (i, name)));
    }
    if required.iter().any(|name| *providers.get(name.as_slice()).unwrap_or(&usize::MAX) >= direct) {
        return None;
    }
    let mut selected = vec![false; all.len()];
    let resolved = bald_elf_replace_reach::archive::select::<Vec<_>>(
        direct,
        &mut selected,
        positional.then_some(&positions),
        |i, ask| {
            for name in &outgoing[i] {
                ask(*providers.get(name)?);
            }
            Some(())
        },
    )?;
    if !resolved {
        return Some(Outcome::MissedEarlierArchive);
    }
    let member_keys: FxHashSet<_> = all[direct..].iter().map(|(k, _)| k.as_str()).collect();
    let mut old = FxHashSet::default();
    for &key in shelf.loaded.index.keys() {
        let key = std::str::from_utf8(key).ok()?;
        if !paths.contains(key) {
            if !member_keys.contains(key) {
                return None;
            }
            old.insert(key);
        }
    }
    for o in shelf.state.into_iter().flat_map(|s| &s.objects) {
        if !paths.contains(o.key.as_str()) {
            if !member_keys.contains(o.key.as_str()) {
                return None;
            }
            if previous.is_none() {
                let (_, object) = all[direct..].iter().find(|(key, _)| *key == o.key)?;
                if o.hash != bald_input_fingerprint::probe_hash(object.elf.data) {
                    return None;
                }
            }
            old.insert(o.key.as_str());
        }
    }
    if let Some(previous) = previous {
        if previous.iter().any(|key| !member_keys.contains(key.as_str())) {
            return None;
        }
        old = previous.iter().map(String::as_str).collect();
    }
    let mut added = Vec::new();
    let mut retired = Vec::new();
    let mut keys = Vec::new();
    for (i, (key, object)) in all.iter().enumerate().skip(direct) {
        let member = || (key.clone(), object.elf.data);
        match membership::Change::between(old.contains(key.as_str()), selected[i]) {
            membership::Change::Add => added.push(member()),
            membership::Change::Retire => retired.push(member()),
            membership::Change::Keep => {}
        }
        if selected[i] {
            keys.push(key.clone());
        }
    }
    // An unchanged live relocation can switch between zero and an archive
    // address without changing the reachability of its containing section.
    let mut readers = FxHashSet::default();
    let mut rebound = FxHashMap::default();
    for (reader, name) in weak {
        if !selected[reader] {
            continue;
        }
        // Names outside the complete provider table may have script bindings.
        let provider = *providers.get(name)?;
        if provider >= direct
            && let Some(binding) = membership::weak_change(old.contains(all[provider].0.as_str()), selected[provider])
        {
            readers.insert(all[reader].0.clone());
            rebound.insert(name, binding);
        }
    }
    let definitions = providers.into_iter().filter_map(|(name, i)| selected[i].then_some(name)).collect();
    let files = all.into_iter().zip(selected).filter_map(|(f, selected)| selected.then_some(f)).collect();
    let mut population = analyze(image, shelf, files, Vec::new(), required, hooks).ok()??;
    for input in &mut population.inputs {
        input.adopt |= readers.contains(input.key.as_str());
    }
    Some(Outcome::Selected(Selection { population, selected: keys, added, retired, definitions, rebound }))
}

impl<'a> Selection<'a> {
    /// Every selected direct or member object that referred to this symbol
    /// weakly is being rewritten for the new binding.
    pub fn rebound(&self) -> &FxHashMap<&'a [u8], bald_elf_replace_plan::WeakBinding> {
        &self.rebound
    }

    pub fn into_members(self) -> Vec<String> {
        self.selected
    }

    pub fn apply(
        &self,
        image: &Image<'_>,
        shelf: &'a Shelf<'_, '_, '_>,
        changed: &mut Vec<Changed<'a>>,
    ) -> Result<FxHashSet<Vec<u8>>, String> {
        let mut unused = FxHashSet::default();
        for (key, bytes) in &self.added {
            if !changed.iter().any(|c| &c.key == key) {
                changed.push(Changed {
                    key: key.clone(),
                    rekey: None,
                    hash: bald_input_fingerprint::probe_hash(bytes),
                    object: Object::parse_in(bytes, &shelf.copies)?,
                    old: Old::default(),
                });
            }
        }
        for (key, bytes) in &self.retired {
            super::super::adopt(shelf.loaded, image, shelf.state, changed, key, bytes, &shelf.copies)?;
            let c = changed.iter_mut().find(|c| &c.key == key).ok_or("cannot recover retired archive member")?;
            c.hash = 0;
            c.object = Object::parse(bald_elf_replace_object::empty())?;
        }
        for c in changed.iter() {
            unused.extend(c.old.globals.keys().filter(|name| !self.definitions.contains(name.as_slice())).cloned());
        }
        self.population.apply(image, shelf, changed, &mut unused)?;
        Ok(unused)
    }
}
