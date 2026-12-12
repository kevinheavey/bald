//! Recompute static reachability. A previous address alone does not prove liveness.
mod detached;
pub mod selection;
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_object::Object;
use bald_elf_replace_reach::input::ordinary;
use bald_elf_types::{EM_X86_64, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, STT_NOTYPE, STT_OBJECT};
use bald_gc_edges::walk;
use rustc_hash::{FxHashMap, FxHashSet};

struct Input<'a> {
    key: String,
    bytes: &'a [u8],
    live: Vec<bool>,
    adopt: bool,
    fixed_winner: bool,
}
pub struct Population<'a> {
    inputs: Vec<Input<'a>>,
    dead: FxHashSet<Vec<u8>>,
}
#[derive(Clone, Copy)]
pub struct DefaultHooks {
    pub init: bool,
    pub fini: bool,
}
pub fn read<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &'a Shelf<'_, '_, '_>,
    changed: &[Changed<'a>],
    required: &FxHashSet<Vec<u8>>,
    default_hooks: DefaultHooks,
) -> Result<Option<Population<'a>>, String> {
    if image.pie
        || image.dynamic.is_some()
        || image.symtab.is_none()
        || image.dynsym.is_some()
        || image.elf.header.machine != EM_X86_64
        || shelf.others.changes.cache.rename.is_some()
    {
        return Ok(None);
    }
    let Some(paths) = shelf.others.noted() else { return Ok(None) };
    if paths.len() != shelf.order.len()
        || paths.len() != shelf.loaded.index.len()
        || !paths.iter().all(|p| shelf.order.contains_key(*p) && shelf.loaded.index.contains_key(p.as_bytes()))
    {
        return Ok(None);
    }
    let detached = detached::objects(shelf, changed, required);
    let mut files = Vec::new();
    let mut archives = Vec::new();
    for &key in paths {
        if detached.contains_key(key) {
            continue;
        }
        let data = match changed.iter().find(|c| c.key == key) {
            Some(c) => c.object.elf.data,
            None => shelf.others.mapped(key).1.ok_or_else(|| format!("cannot read {key} for section GC"))?,
        };
        if data.starts_with(b"!<arch>\n") {
            if shelf.others.changes.files.iter().any(|input| input.cache_path == key)
                || shelf.state.is_some_and(|s| s.objects.iter().any(|o| o.key.ends_with(')')))
            {
                return Ok(None);
            }
            archives.push(shelf.order[key]);
            continue;
        }
        let Ok(object) = Object::parse(par, data) else { return Ok(None) };
        if !ordinary::<false>(par, &object) {
            return Ok(None);
        }
        files.push((key.to_owned(), object));
    }
    analyze(par, image, shelf, files, archives, required, default_hooks, None)
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn analyze<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    files: Vec<(String, Object<'a>)>,
    mut archives: Vec<usize>,
    required: &FxHashSet<Vec<u8>>,
    default_hooks: DefaultHooks,
    winners: Option<&FxHashMap<&[u8], bald_elf_replace_reach::archive::SelectedOwner>>,
) -> Result<Option<Population<'a>>, String> {
    let mut definitions = FxHashMap::default();
    let mut witnesses = Vec::with_capacity(files.len());
    let mut shadowed = Vec::new();
    for (file, (_, object)) in files.iter().enumerate() {
        let mut names = vec![None; object.elf.sections.len()];
        for (i, symbol) in object.symbols.iter().enumerate().filter(|(_, s)| s.binding() != STB_LOCAL) {
            if !matches!(symbol.binding(), STB_GLOBAL | STB_WEAK)
                || !matches!(symbol.kind(), STT_FUNC | STT_OBJECT | STT_NOTYPE)
                || symbol.visibility() != 0
            {
                return Ok(None);
            }
            let name = object.symbol_name(i);
            if name.contains(&b'@') || name.starts_with(b"__start_") || name.starts_with(b"__stop_") {
                return Ok(None);
            }
            if symbol.shndx == 0 {
                continue;
            }
            let section = symbol.shndx as usize;
            if !symbol.in_section() || object.ignored_by_patch(section) || name.is_empty() {
                return Ok(None);
            }
            let winner = winners.and_then(|w| w.get(name));
            if winner.is_some_and(|owner| owner.index() != file) {
                if symbol.binding() != STB_WEAK {
                    return Ok(None);
                }
                shadowed.push((file, section, name));
                continue;
            }
            if definitions.insert(name, (file, section)).is_some() {
                return Ok(None);
            }
            // A contested name in the old image may describe a different owner.
            if winner.is_none() {
                names[section] = Some(name);
            }
        }
        if object
            .elf
            .sections
            .iter()
            .enumerate()
            .any(|(i, s)| !object.ignored_by_patch(i) && s.size != 0 && names[i].is_none())
        {
            return Ok(None);
        }
        witnesses.push(names);
    }
    if !archives.is_empty() {
        // The complete cold manifest above contains no member records.
        // An unchanged archive remains unopened if no outstanding strong
        // demand reaches it before a direct definition. Check undefined
        // symbols even in sections that GC will subsequently discard.
        archives.sort_unstable();
        let settled = |name: &[u8], next: Option<&usize>| {
            definitions.get(name).is_some_and(|&(file, _)| next.is_none_or(|&at| shelf.order[&files[file].0] < at))
        };
        if required.iter().any(|name| !settled(name, archives.first())) {
            return Ok(None);
        }
        for (key, object) in &files {
            let next = archives.get(archives.partition_point(|&at| at < shelf.order[key]));
            if object.symbols.iter().enumerate().any(|(i, symbol)| {
                symbol.binding() == STB_GLOBAL && symbol.shndx == 0 && !settled(object.symbol_name(i), next)
            }) {
                return Ok(None);
            }
        }
    }
    let mut masks: Vec<Vec<bool>> = files.iter().map(|(_, o)| vec![false; o.elf.sections.len()]).collect();
    let hooks = [default_hooks.init.then_some(b"_init".as_slice()), default_hooks.fini.then_some(b"_fini")]
        .into_iter()
        .flatten();
    let retained = files.iter().enumerate().flat_map(|(file, (_, o))| {
        o.elf
            .sections
            .iter()
            .enumerate()
            .filter(|(i, s)| !o.ignored_by_patch(*i) && s.flags & bald_elf_types::SHF_GNU_RETAIN != 0)
            .map(move |(i, _)| (file, i))
    });
    let roots = required
        .iter()
        .map(Vec::as_slice)
        .chain(hooks)
        .filter_map(|name| definitions.get(name).copied())
        .chain(retained);
    if required.is_empty() || required.iter().any(|name| !definitions.contains_key(name.as_slice())) {
        return Ok(None);
    }
    let edges = |(file, section): (usize, usize), ask: &mut dyn FnMut((usize, usize))| {
        let object = &files[file].1;
        let local = |index| (!object.ignored_by_patch(index)).then_some((file, index));
        let global = |index| definitions.get(object.symbol_name(index)).copied();
        object.visit_relocations(par, section, |row| {
            bald_elf_replace_reach::input::edge(row, &object.symbols, local, global, ask)
        })
    };
    let mark = |(file, section): (usize, usize)| !std::mem::replace(&mut masks[file][section], true);
    if walk::walk::<_, Vec<_>>(roots, mark, edges).is_none() {
        return Ok(None);
    }

    let old = image.globals(par, &definitions.keys().copied().collect());
    let mut fixed = FxHashSet::default();
    for (file, section, name) in shadowed {
        if !masks[file][section] {
            continue;
        }
        // Relocations to a live losing alias use the image's strong winner.
        // Tie it to an independently named section of an untouched owner.
        let (owner, section) = definitions[name];
        if !masks[owner][section]
            || !witnesses[owner][section].is_some_and(|anchor| {
                bald_elf_replace_reach::input::fixed_alias(&files[owner].1, section, name, anchor, &old)
            })
        {
            return Ok(None);
        }
        fixed.insert(owner);
    }
    let mut inputs = Vec::with_capacity(files.len());
    let mut dead = FxHashSet::default();
    for (&name, &(file, section)) in &definitions {
        if !masks[file][section] && old.contains_key(name) {
            dead.insert(name.to_vec());
        }
    }
    for (i, (((key, object), live), names)) in files.into_iter().zip(masks).zip(witnesses).enumerate() {
        let mut adopt = false;
        for (index, name) in names.into_iter().enumerate() {
            if let Some(name) = name {
                if old.get(name).is_some_and(Option::is_none) {
                    return Ok(None);
                }
                adopt |= old.contains_key(name) != live[index];
            }
        }
        inputs.push(Input { key, bytes: object.elf.data, live, adopt, fixed_winner: fixed.contains(&i) });
    }
    Ok(Some(Population { inputs, dead }))
}

impl<'a> Population<'a> {
    pub fn apply(
        &self,
        par: &bald_par::Par,
        image: &Image<'_>,
        shelf: &'a Shelf<'_, '_, '_>,
        changed: &mut Vec<Changed<'a>>,
        unused: &mut FxHashSet<Vec<u8>>,
    ) -> Result<(), String> {
        for input in &self.inputs {
            if input.fixed_winner && (input.adopt || changed.iter().any(|c| c.key == input.key)) {
                return Err("a live losing alias needs its proven winner to stay in place".into());
            }
            if input.adopt || changed.iter().any(|c| c.key == input.key && c.old.present.is_some()) {
                bald_elf_replace_moves::adopt(
                    par,
                    shelf.loaded,
                    image,
                    shelf.state,
                    changed,
                    &input.key,
                    input.bytes,
                    &shelf.copies,
                )?;
            }
            if let Some(c) = changed.iter_mut().find(|c| c.key == input.key) {
                c.old.gc_live = Some(input.live.clone());
            }
        }
        unused.extend(self.dead.iter().cloned());
        Ok(())
    }
}
