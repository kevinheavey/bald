//! Recompute membership of positional regular archives. With a
//! unique provider for each name, its extraction is a least fixed point:
//! every strong demand of every selected object participates before GC.
pub mod membership;
use super::{Image, Object, Population, Shelf, analyze, ordinary};
use bald_elf_replace::Changed;
use bald_elf_replace_old::stable;
use bald_elf_replace_plan::Old;
use bald_elf_replace_reach::{archive::ordered, input::symbols};
use bald_elf_types::STB_LOCAL;
use rustc_hash::{FxHashMap, FxHashSet};

pub struct Selection<'a> {
    transfer: Option<Box<bald_elf_replace_transfer::Transfer>>,
    population: Population<'a>,
    selected: Vec<String>,
    properties: bool,
    hashes: Vec<(String, u64)>,
    changes: Vec<(String, &'a [u8], MemberEdit)>,
    definitions: FxHashMap<&'a [u8], bald_elf_replace_reach::archive::SelectedOwner>,
    rebound: FxHashMap<&'a [u8], bald_elf_replace_plan::WeakBinding>,
}

enum MemberEdit {
    Rewrite(u64),
    Add,
    Retire,
}

type PropertySources<'a> = Vec<(&'a str, &'a [u8])>;
type Files<'a> = Vec<(String, Object<'a>)>;

fn members<'a>(par: &bald_par::Par, archive: &str, bytes: &'a [u8]) -> Option<Files<'a>> {
    let mut index = FxHashMap::default();
    let (declared, rows) = bald_ar::gnu_index(bytes)?;
    for (name, offset) in rows {
        if index.insert(name, offset).is_some() {
            return None;
        }
    }
    // An incomplete row ends the iterator before its declared count.
    if index.len() != declared {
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
            let object = Object::parse(par, entry.data).ok()?;
            if symbols(&object)?.member.definitions.iter().any(|(name, _)| index.remove(name) != Some(at)) {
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
    FullLink(&'static str),
}

pub fn read<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &'a Shelf<'_, '_, '_>,
    changed: &[Changed<'a>],
    required: &FxHashSet<Vec<u8>>,
    hooks: super::DefaultHooks,
) -> Option<Outcome<'a>> {
    if image.pie
        || image.dynamic.is_some()
        || image.symtab.is_none()
        || image.dynsym.is_some()
        || shelf.state.is_some_and(|s| s.shared_ownership)
        || shelf.others.changes.cache.rename.is_some()
        || shelf.others.changes.churn.is_some()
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
    let changed_archives: FxHashMap<_, _> = shelf
        .others
        .changes
        .files
        .iter()
        .filter(|c| c.data.starts_with(b"!<arch>\n"))
        .map(|c| (c.cache_path.as_str(), c.data))
        .collect();
    let mut remaining =
        bald_performance_policy::fast_relink::PRODUCTION.replace_sooner_bytes(image.elf.data.len() as u64, false);
    let mut all = Vec::new();
    let mut archived = Vec::new();
    let mut positions = Vec::new();
    let mut member_positions = Vec::new();
    let detached = super::detached::objects(shelf, changed, required);
    let mut archive_mentions = FxHashSet::default();
    let mut ordered: Vec<_> = paths.iter().copied().collect();
    // Inspect every archive before omitting a cold standalone direct input.
    // An unselected member can introduce a new request or competing name.
    ordered.sort_unstable_by_key(|p| (!p.ends_with(".a"), shelf.order[*p]));
    for path in ordered {
        if detached.get(path).is_some_and(|key| !archive_mentions.contains(key)) {
            continue;
        }
        let data = match changed_archives.get(path) {
            Some(&data) => data,
            None => match changed.iter().find(|c| c.key == path) {
                Some(c) => c.object.elf.data,
                None => shelf.others.mapped(path).1?,
            },
        };
        remaining = remaining.checked_sub(data.len() as u64)?;
        if path.ends_with(".a") {
            if !data.starts_with(bald_ar::ARCHIVE_MAGIC) {
                return None;
            }
            let files = members(par, path, data)?;
            if !detached.is_empty() {
                for (_, o) in &files {
                    archive_mentions.extend(
                        o.symbols
                            .iter()
                            .enumerate()
                            .filter(|(_, s)| s.binding() != STB_LOCAL)
                            .map(|(i, _)| bald_input_name::name_key(shelf.keys, o.symbol_name(i))),
                    );
                }
            }
            member_positions.extend(std::iter::repeat_n(shelf.order[path], files.len()));
            archived.extend(files);
        } else {
            all.push((path.to_owned(), Object::parse(par, data).ok()?));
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
    let mut rows = Vec::new();
    let mut plain = Vec::new();
    let mut weak = Vec::new();
    let mut contested = FxHashSet::default();
    for (i, (_, object)) in all.iter().enumerate() {
        let symbols = symbols(object)?;
        for &(name, _) in &symbols.member.definitions {
            if providers.insert(name, i).is_some() {
                contested.insert(name);
            }
        }
        plain.push(symbols.ordinary);
        rows.push(symbols.member);
        weak.extend(symbols.weak_references.into_iter().map(|name| (i, name)));
    }
    let mut selected = vec![false; all.len()];
    // The unique-provider fast path only visits dependency edges. Competing
    // providers require the command's actual extraction and binding order.
    if !contested.is_empty() {
        if required.iter().any(|name| contested.contains(name.as_slice()))
            || weak.iter().any(|(_, name)| contested.contains(name))
        {
            return Some(Outcome::FullLink("a competing root or weak reference needs full resolution"));
        }
        let search = if shelf.context.lld() { ordered::Search::Lazy } else { ordered::Search::Positional };
        let Some(winners) = ordered::scan(&rows, direct, &positions, search, &mut selected) else {
            return Some(Outcome::FullLink("competing definitions or unresolved demands need full resolution"));
        };
        providers.extend(winners);
    } else {
        let resolved = bald_elf_replace_reach::archive::select::<Vec<_>>(
            direct,
            &mut selected,
            positional.then_some(&positions),
            |i, ask| {
                for name in &rows[i].demands {
                    ask(*providers.get(name)?);
                }
                Some(())
            },
        )?;
        if !resolved {
            return Some(Outcome::FullLink("a strong demand reaches an earlier unselected archive"));
        }
    }
    if required.iter().any(|name| *providers.get(name.as_slice()).unwrap_or(&usize::MAX) >= direct) {
        return None;
    }
    let member_keys: FxHashSet<_> = all[direct..].iter().map(|(k, _)| k.as_str()).collect();
    if changed.iter().any(|c| !paths.contains(c.key.as_str()) && !member_keys.contains(c.key.as_str())) {
        return None;
    }
    let mut old = FxHashSet::default();
    if let Some(previous) = previous {
        // Cold records and placement tombstones may outlast a physical
        // member. Only the last published selection owns the old image.
        old.extend(previous.iter().map(String::as_str));
    } else {
        for &key in shelf.loaded.index.keys() {
            let key = std::str::from_utf8(key).ok()?;
            if !paths.contains(key) {
                if !member_keys.contains(key) {
                    return None;
                }
                old.insert(key);
            }
        }
        for o in shelf.state.into_iter().flat_map(|s| &s.objects).filter(|o| !paths.contains(o.key.as_str())) {
            let (_, object) = all[direct..].iter().find(|(key, _)| *key == o.key)?;
            if o.hash != bald_input_fingerprint::probe_hash(object.elf.data) && !changed.iter().any(|c| c.key == o.key)
            {
                return None;
            }
            old.insert(o.key.as_str());
        }
    }
    // An inactive archive member supplies only index facts. Sections and
    // metadata matter for every new selected input and every old owner we retire.
    let mut properties = image.elf.find(b".note.gnu.property").is_some();
    for (i, (key, object)) in all.iter().enumerate() {
        if selected[i] || old.contains(key.as_str()) {
            if !plain[i] || !ordinary::<true>(par, object) {
                return None;
            }
            properties |= object.elf.find(b".note.gnu.property").is_some();
        }
    }
    let mut changes = Vec::new();
    let mut keys = Vec::new();
    let mut hashes = Vec::new();
    let known: FxHashMap<&str, u64> = shelf
        .state
        .into_iter()
        .flat_map(|s| {
            s.unchanged.iter().map(|(k, h)| (k.as_str(), *h)).chain(s.objects.iter().map(|o| (o.key.as_str(), o.hash)))
        })
        .collect();
    for &key in old.iter().filter(|key| !member_keys.contains(**key)) {
        // A verified edit of this archive explains the missing owner. Its
        // previous placement comes from the state or cold placement record.
        if !changed_archives.contains_key(key.split_once('(')?.0) || !known.contains_key(key) {
            return None;
        }
        // A physically removed member can have supplied the executable stack.
        if !image
            .elf
            .segments
            .iter()
            .any(|s| s.kind == bald_elf_types::PT_GNU_STACK && s.flags & bald_elf_types::PF_X == 0)
        {
            return Some(Outcome::FullLink("cannot recover removed member's stack requirement"));
        }
        properties = true; // Its previous note bytes are unavailable.
        changes.push((key.to_owned(), bald_elf_replace_object::empty(), MemberEdit::Rewrite(0)));
    }
    for (i, (key, object)) in all.iter().enumerate().skip(direct) {
        let member = |edit| (key.clone(), object.elf.data, edit);
        let in_edit = changed_archives.contains_key(key.split_once('(')?.0);
        if selected[i] || (previous.is_some() && in_edit && old.contains(key.as_str())) {
            let prior = known.get(key.as_str()).copied();
            let hash = if in_edit || prior.is_none() || !old.contains(key.as_str()) {
                bald_input_fingerprint::probe_hash(object.elf.data)
            } else {
                prior?
            };
            if previous.is_some() && in_edit && old.contains(key.as_str()) && hash != prior? {
                changes.push(member(MemberEdit::Rewrite(hash)));
            }
            if selected[i] {
                hashes.push((key.clone(), hash));
            }
        }
        match membership::Change::between(old.contains(key.as_str()), selected[i]) {
            membership::Change::Add => changes.push(member(MemberEdit::Add)),
            membership::Change::Retire => changes.push(member(MemberEdit::Retire)),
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
    // analyze preserves the order of the selected inputs.
    let owners: Vec<_> = bald_elf_replace_reach::archive::SelectedOwner::positions(&selected).collect();
    let definitions: FxHashMap<_, _> =
        providers.into_iter().filter_map(|(name, i)| owners[i].map(|owner| (name, owner))).collect();
    let winners: FxHashMap<_, _> = contested.into_iter().filter_map(|n| definitions.get(n).map(|&i| (n, i))).collect();
    let files = all.into_iter().zip(selected).filter_map(|(f, selected)| selected.then_some(f)).collect();
    let Some(mut population) =
        analyze(par, image, shelf, files, Vec::new(), required, hooks, (!winners.is_empty()).then_some(&winners))
            .ok()?
    else {
        return (!winners.is_empty())
            .then_some(Outcome::FullLink("a competing symbol has no independent section ownership proof"));
    };
    for input in &mut population.inputs {
        input.adopt |= readers.contains(input.key.as_str());
    }
    Some(Outcome::Selected(Selection {
        transfer: None,
        population,
        selected: keys,
        properties,
        hashes,
        changes,
        definitions,
        rebound,
    }))
}

impl<'a> Selection<'a> {
    /// Materialize the complete selected property population only for a
    /// link that needs it. Even a no-note direct input affects AND features.
    pub fn property_sources<'s>(&'s self, shelf: &'s Shelf<'_, '_, '_>) -> Result<Option<PropertySources<'s>>, String> {
        if !self.properties {
            return Ok(None);
        }
        let mut sources: Vec<_> = self.population.inputs.iter().map(|i| (i.key.as_str(), i.bytes)).collect();
        let present: FxHashSet<_> = sources.iter().map(|&(key, _)| key).collect();
        for key in shelf.order.keys().filter(|key| !key.ends_with(".a") && !present.contains(key.as_str())) {
            sources.push((key.as_str(), shelf.others.mapped(key).1.ok_or("cannot read a selected property input")?));
        }
        Ok(Some(sources))
    }

    /// Cold archive records can outlast extraction. Only a surviving
    /// relocation in a currently selected, unreplaced owner could rebind.
    pub fn check_new_definitions(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<Vec<u8>>,
        changed: &[Changed<'_>],
    ) -> Result<(), String> {
        if names.is_empty() {
            return Ok(());
        }
        let whole: FxHashSet<_> = changed.iter().filter(|c| c.old.present.is_none()).map(|c| c.key.as_str()).collect();
        for input in self.population.inputs.iter().filter(|i| !whole.contains(i.key.as_str())) {
            let object = Object::parse(par, input.bytes)?;
            bald_elf_replace_reach::input::check_new_definitions(par, &object, &input.live, names)?;
        }
        Ok(())
    }

    /// Every selected direct or member object that referred to this symbol
    /// weakly is being rewritten for the new binding.
    pub fn rebound(&self) -> &FxHashMap<&'a [u8], bald_elf_replace_plan::WeakBinding> {
        &self.rebound
    }

    /// Inactive member bytes may change while both the selected owners and
    /// every live contribution of the published image stay identical.
    pub fn unchanged(&self) -> bool {
        self.changes.is_empty() && self.population.inputs.iter().all(|i| !i.adopt)
    }

    pub fn record(self, state: &mut bald_elf_replace_state::State, changed: usize) -> Result<(), String> {
        if let Some(transfer) = self.transfer {
            if changed != 2 || !transfer.published(state) {
                return Err("an archive successor did not acquire the original function entry".into());
            }
            // The prior selection excluded shared storage. These two objects
            // exchanged one exclusive, unmoved range.
            state.shared_ownership = false;
        }
        state.selected_members = Some(self.selected);
        state.remember(self.hashes);
        Ok(())
    }

    pub fn apply(
        &mut self,
        par: &bald_par::Par,
        image: &Image<'_>,
        shelf: &'a Shelf<'_, '_, '_>,
        changed: &mut Vec<Changed<'a>>,
    ) -> Result<FxHashSet<Vec<u8>>, String> {
        let mut unused = FxHashSet::default();
        for (key, bytes, edit) in &self.changes {
            let (old, hash) = match edit {
                MemberEdit::Retire => {
                    bald_elf_replace_moves::adopt(
                        par,
                        shelf.loaded,
                        image,
                        shelf.state,
                        changed,
                        key,
                        bytes,
                        &shelf.copies,
                    )?;
                    let c =
                        changed.iter_mut().find(|c| &c.key == key).ok_or("cannot recover retired archive member")?;
                    c.hash = 0;
                    c.object = Object::parse(par, bald_elf_replace_object::empty())?;
                    continue;
                }
                _ if changed.iter().any(|c| &c.key == key) => continue,
                MemberEdit::Rewrite(hash) => {
                    let state = shelf.state.ok_or("missing archive selection state")?;
                    (bald_elf_replace_old::edited_member(par, shelf.loaded, image, state, key, bytes)?, *hash)
                }
                MemberEdit::Add => (Old::default(), bald_input_fingerprint::probe_hash(bytes)),
            };
            changed.push(Changed {
                key: key.clone(),
                rekey: None,
                hash,
                object: Object::parse_in(par, bytes, &shelf.copies)?,
                old,
            });
        }
        self.population.apply(par, image, shelf, changed, &mut unused)?;
        self.transfer = None;
        for c in changed.iter() {
            for name in c.old.globals.keys() {
                match self.definitions.get(name.as_slice()) {
                    None => {
                        unused.insert(name.clone());
                    }
                    Some(&owner) if self.population.inputs[owner.index()].key != c.key => {
                        let key = &self.population.inputs[owner.index()].key;
                        let next = changed.iter().find(|n| &n.key == key && changed.len() == 2);
                        let handoff = next.and_then(|n| {
                            bald_elf_replace_transfer::Transfer::function(
                                &c.old,
                                &c.object,
                                name,
                                (&n.old, &n.object, key),
                            )
                        });
                        self.transfer = Some(Box::new(handoff.ok_or("a live symbol changed its defining object")?));
                    }
                    _ => {}
                }
            }
        }
        Ok(unused)
    }
}
