//! Recompute section reachability when the entire static link consists of
//! ordinary named input sections. A previous address is evidence of where
//! to patch a section, never evidence that the new program still needs it.
mod detached;
pub mod selection;
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_object::Object;
use bald_elf_replace_reach::walk;
use bald_elf_types::{
    EM_X86_64, R_X86_64_64, R_X86_64_PC32, R_X86_64_PLT32, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_NOBITS,
    SHT_PROGBITS, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, STT_NOTYPE, STT_OBJECT,
};
use rustc_hash::{FxHashMap, FxHashSet};

const SHF_GNU_RETAIN: u64 = 0x20_0000;

struct Input<'a> {
    key: String,
    bytes: &'a [u8],
    live: Vec<bool>,
    adopt: bool,
}

pub struct Population<'a> {
    inputs: Vec<Input<'a>>,
    dead: FxHashSet<Vec<u8>>,
}

/// The supported sections have ordinary script placement, and each nonempty
/// one has a unique external definition that witnesses its previous presence.
/// Unwind records may refer back to code only through FDE initial locations.
fn ordinary(object: &Object<'_>) -> bool {
    if object.elf.header.machine != EM_X86_64 || !object.groups.is_empty() {
        return false;
    }
    for (index, section) in object.elf.sections.iter().enumerate().filter(|(i, _)| object.allocated(*i)) {
        let name = object.section_name(index);
        if name == b".eh_frame" {
            if section.flags != SHF_ALLOC || section.kind != SHT_PROGBITS {
                return false;
            }
            let frames = object.elf.bytes(index).and_then(|bytes| bald_elf_replace_eh::parse(bytes).ok());
            let Some(frames) = frames else { return false };
            let relocs = object.relocations_of(index);
            if relocs.len() != frames.fdes.len()
                || !frames.fdes.iter().zip(relocs).all(|(fde, rela)| {
                    fde.lsda.is_none()
                        && rela.offset == fde.begin as u64
                        && rela.kind == R_X86_64_PC32
                        && object.symbols.get(rela.sym as usize).is_some_and(|s| {
                            s.binding() == STB_LOCAL && s.in_section() && object.allocated(s.shndx as usize)
                        })
                })
            {
                return false;
            }
            continue;
        }
        let ordinary_name = [b".text".as_slice(), b".rodata", b".data", b".bss"].iter().any(|prefix| {
            name.strip_prefix(*prefix).is_some_and(|suffix| suffix.is_empty() || suffix.starts_with(b"."))
        });
        if !ordinary_name
            || !matches!(section.kind, SHT_NOBITS | SHT_PROGBITS)
            || section.flags & !(SHF_ALLOC | SHF_EXECINSTR | SHF_WRITE | SHF_GNU_RETAIN) != 0
        {
            return false;
        }
    }
    true
}

pub fn read<'a>(
    image: &Image<'_>,
    shelf: &'a Shelf<'_, '_, '_>,
    changed: &[Changed<'a>],
    required: &FxHashSet<Vec<u8>>,
    default_hooks: [bool; 2],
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
        let Ok(object) = Object::parse(data) else { return Ok(None) };
        if !ordinary(&object) {
            return Ok(None);
        }
        files.push((key.to_owned(), object));
    }
    analyze(image, shelf, files, archives, required, default_hooks, None)
}

fn analyze<'a>(
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    files: Vec<(String, Object<'a>)>,
    mut archives: Vec<usize>,
    required: &FxHashSet<Vec<u8>>,
    default_hooks: [bool; 2],
    winners: Option<&FxHashMap<&[u8], usize>>,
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
            if winner.is_some_and(|&owner| owner != file) {
                if symbol.binding() != STB_WEAK {
                    return Ok(None);
                }
                shadowed.push((file, section));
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
    let hooks =
        [b"_init".as_slice(), b"_fini"].into_iter().zip(default_hooks).filter_map(|(name, used)| used.then_some(name));
    let retained = files.iter().enumerate().flat_map(|(file, (_, o))| {
        o.elf
            .sections
            .iter()
            .enumerate()
            .filter(|(i, s)| !o.ignored_by_patch(*i) && s.flags & SHF_GNU_RETAIN != 0)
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
        for rela in object.relocations_of(section) {
            if !matches!(rela.kind, R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_64) {
                return None;
            }
            let sym = rela.sym as usize;
            let symbol = object.symbols.get(sym)?;
            let target = if symbol.binding() == STB_LOCAL {
                if !symbol.in_section() || object.ignored_by_patch(symbol.shndx as usize) {
                    return None;
                }
                (file, symbol.shndx as usize)
            } else if let Some(&target) = definitions.get(object.symbol_name(sym)) {
                target
            } else if symbol.binding() == STB_WEAK {
                continue;
            } else {
                return None;
            };
            ask(target);
        }
        Some(())
    };
    let mark = |(file, section): (usize, usize)| !std::mem::replace(&mut masks[file][section], true);
    if walk::walk::<_, Vec<_>>(roots, mark, edges).is_none() {
        return Ok(None);
    }

    // A discarded losing section contributes no definition to the writer.
    // A live losing alias needs per-symbol ownership at publication.
    if shadowed.iter().any(|&(file, section)| masks[file][section]) {
        return Ok(None);
    }
    let old = image.globals(&definitions.keys().copied().collect());
    let mut inputs = Vec::with_capacity(files.len());
    let mut dead = FxHashSet::default();
    for (&name, &(file, section)) in &definitions {
        if !masks[file][section] && old.contains_key(name) {
            dead.insert(name.to_vec());
        }
    }
    for (((key, object), live), names) in files.into_iter().zip(masks).zip(witnesses) {
        let mut adopt = false;
        for (index, name) in names.into_iter().enumerate() {
            if let Some(name) = name {
                if old.get(name).is_some_and(Option::is_none) {
                    return Ok(None);
                }
                adopt |= old.contains_key(name) != live[index];
            }
        }
        inputs.push(Input { key, bytes: object.elf.data, live, adopt });
    }
    Ok(Some(Population { inputs, dead }))
}

impl<'a> Population<'a> {
    pub fn apply(
        &self,
        image: &Image<'_>,
        shelf: &'a Shelf<'_, '_, '_>,
        changed: &mut Vec<Changed<'a>>,
        unused: &mut FxHashSet<Vec<u8>>,
    ) -> Result<(), String> {
        for input in &self.inputs {
            if input.adopt || changed.iter().any(|c| c.key == input.key && c.old.present.is_some()) {
                super::adopt(shelf.loaded, image, shelf.state, changed, &input.key, input.bytes, &shelf.copies)?;
            }
            if let Some(c) = changed.iter_mut().find(|c| c.key == input.key) {
                c.old.gc_live = Some(input.live.clone());
            }
        }
        unused.extend(self.dead.iter().cloned());
        Ok(())
    }
}
