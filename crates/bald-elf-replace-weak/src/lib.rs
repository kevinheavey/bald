//! What only the image can say of how its link binds a name: whether it
//! leaves a weak reference nothing defines to the loader, with a dynamic
//! symbol, or binds it to zero itself (the options and the target decide;
//! the image shows which they chose), and which shared-library variables
//! it holds copies of.
pub mod rebound;
use bald_elf_replace::Changed;
use bald_elf_replace_elf::Symbol;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_types::{SHF_WRITE, SHN_UNDEF, STB_WEAK};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Fail where a changed object named a variable the image holds a copy of
/// and no longer reads it directly, and no unchanged object is known to. A link copies a shared library's variable into the image only
/// while some object reads it without the GOT: without its last such read a
/// full link imports the variable instead, and what the object read before
/// the cache does not say.
pub fn copies_still_read(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
) -> Result<(), String> {
    let machine = image.machine.ok_or("the image's machine is not re-placed")?;
    let copied = image.copied_names(par)?;
    let mut unsure: FxHashSet<&[u8]> = FxHashSet::default();
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        let named = previously_named(par, shelf, &c.key, &copied);
        let read = directly(par, image, machine, &c.object, &named, &|_| true);
        unsure.extend(named.difference(&read));
    }
    let unsure: Vec<&[u8]> = copied.into_iter().filter(|name| unsure.contains(name)).collect();
    match first_unread(par, image, machine, shelf, changed, &unsure) {
        Some(name) => {
            let name = String::from_utf8_lossy(name);
            Err(format!("the last direct read of {name} may have gone, and its copy with it"))
        }
        None => Ok(()),
    }
}

/// Those of `names` the object `key` named in the cached link or as a patch
/// placed it.
fn previously_named<'n>(
    par: &bald_par::Par,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    key: &str,
    names: &[&'n [u8]],
) -> FxHashSet<&'n [u8]> {
    if names.is_empty() {
        return FxHashSet::default();
    }
    if let Some(record) = shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == key)) {
        let names: FxHashSet<&[u8]> = names.iter().copied().collect();
        let old = record.undefined.iter().chain(record.names.iter().map(|n| &n.name)).chain(&record.spare);
        return old.filter_map(|old| names.get(old.as_slice()).copied()).collect();
    }
    let names: FxHashMap<_, &[u8]> =
        names.iter().map(|name| (bald_input_name::name_key(shelf.keys, name), *name)).collect();
    // `key` is the stable form, a codegen unit's session dropped.
    let entry = bald_elf_replace_old::recorded(par, shelf.loaded, key);
    let old = entry.into_iter().flat_map(|entry| entry.meta());
    old.filter_map(|meta| names.get(&(meta.len, meta.h, meta.c)).copied()).collect()
}

/// Those of `names` that a section of `object` that `kept` takes reads directly.
fn directly<'n>(
    par: &bald_par::Par,
    image: &Image<'_>,
    machine: bald_elf_replace_arch::Machine,
    object: &Object<'_>,
    names: &FxHashSet<&'n [u8]>,
    kept: &dyn Fn(usize) -> bool,
) -> FxHashSet<&'n [u8]> {
    let mut read = FxHashSet::default();
    if names.is_empty() {
        return read;
    }
    let named = |i: usize| Some((i as u32, *names.get(object.symbol_name(i))?));
    let symbols: FxHashMap<u32, &[u8]> = (0..object.symbols.len()).filter_map(named).collect();
    for section in (0..object.elf.sections.len()).filter(|&section| kept(section)) {
        if read.len() == symbols.len() {
            break;
        }
        let writable = object.elf.sections[section].flags & SHF_WRITE != 0;
        let relocations = object.applied_relocations_of(par, section, image.tls_calls);
        let direct = relocations.iter().filter(|rela| machine.reads_directly(rela.kind, !writable));
        read.extend(direct.filter_map(|rela| symbols.get(&rela.sym)));
    }
    read
}

/// Fail where a name the changed objects newly define is one the image
/// holds as a local outside them. A link that makes hidden definitions
/// local (LLD's, one that exports dynamically, one with a version script)
/// leaves another object's definition of the name so: a strong one that
/// wins over the changed object's weak one, which a full link finds.
pub fn shadowed(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'_>],
    new: &FxHashSet<Vec<u8>>,
) -> Result<(), String> {
    let Some(table) = image.symtab.filter(|_| !new.is_empty()) else {
        return Ok(());
    };
    let own = |address: u64| {
        let within = |&(at, size, _): &(u64, u64, bool)| at <= address && address < at.saturating_add(size.max(1));
        changed.iter().any(|c| c.old.ranges.iter().any(within))
    };
    // A large image has a million symbols to name.
    let shadow = |symbol: &&Symbol| {
        if symbol.binding() != bald_elf_types::STB_LOCAL || !symbol.in_section() || matches!(symbol.kind(), 3 | 4) {
            return false;
        }
        let name = image.elf.symbol_name(table, **symbol).unwrap_or_default();
        new.contains(name)
            && image.localized_provenance(name) != Some(false)
            && !(symbol.kind() != bald_elf_types::STT_TLS && own(symbol.value))
    };
    let symbols = image.symbols(par).ok_or("the image symbols are unreadable")?;
    match par.iter(symbols).find_first(shadow) {
        Some(symbol) => {
            let name = String::from_utf8_lossy(image.elf.symbol_name(table, *symbol).unwrap_or_default());
            Err(format!("{name} is also a local of the image, which a full link may choose"))
        }
        None => Ok(()),
    }
}

/// Whether the names of `unbound`, which the changed objects refer to
/// weakly and nothing defines, become weak imports. An image whose own
/// such names tell both ways or neither, and a reference the link may
/// bind either way, take a full link to decide. A weak import that a shared
/// library defines, as libc.so does `__cxa_finalize`, tells nothing.
pub fn published(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    table: usize,
    symbols: &[Symbol],
    changed: &[Changed<'_>],
    unbound: &FxHashSet<&[u8]>,
) -> Result<bool, String> {
    let dynamic = image.dynsym.ok_or("the image has no dynamic symbols")?;
    let imported: FxHashSet<&[u8]> =
        (image.elf.symbols(par, dynamic).ok_or("the image's .dynsym is malformed")?.iter())
            .filter(|symbol| symbol.shndx == u32::from(SHN_UNDEF))
            .filter_map(|symbol| image.elf.symbol_name(dynamic, *symbol))
            .collect();
    let unresolved = |symbol: &&Symbol| symbol.shndx == u32::from(SHN_UNDEF) && symbol.binding() == STB_WEAK;
    let (mut left, mut bound) = (FxHashSet::default(), 0);
    for name in symbols.iter().filter(unresolved).filter_map(|symbol| image.elf.symbol_name(table, *symbol)) {
        // The symbol table names an import with its version.
        let name = name.split(|&byte| byte == b'@').next().unwrap_or_default();
        if name.is_empty() {
            continue;
        }
        if imported.contains(name) {
            left.insert(name.to_vec());
        } else {
            bound += 1;
        }
    }
    if !left.is_empty() {
        let provided = shelf.others.dsos(par, &left)?.defined;
        left.retain(|name| !provided.contains_key(name));
    }
    match (left.len(), bound) {
        (0, 0) => return Err("the image does not show how its link binds a weak reference nothing defines".into()),
        (0, _) => return Ok(false),
        (_, 0) => {}
        _ => return Err("the image binds weak references nothing defines in more than one way".into()),
    }
    // A load through the GOT and a call are the loader's to bind; what
    // other forms get depends on more than the image shows.
    let machine = image.machine.ok_or("the image's machine is not re-placed")?;
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        for section in 0..c.object.elf.sections.len() {
            for rela in c.object.applied_relocations_of(par, section, image.tls_calls) {
                if !machine.loader_bound(rela.kind) && unbound.contains(c.object.symbol_name(rela.sym as usize)) {
                    return Err("a weak reference nothing defines needs a full link to bind".into());
                }
            }
        }
    }
    Ok(true)
}

/// The sections of the unchanged object `key` (in its stable form) that the image has.
fn kept_sections(
    par: &bald_par::Par,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    key: &str,
) -> FxHashSet<usize> {
    match shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == key)) {
        Some(object) => match &object.present {
            Some(present) => present.iter().map(|&(i, _)| i as usize).collect(),
            None => object.placed.iter().map(|&(i, _)| i as usize).collect(),
        },
        None => {
            let entry = bald_elf_replace_old::recorded(par, shelf.loaded, key);
            let blob = entry.and_then(|entry| bald_input_cache_fingerprint::decode_patch_blob(entry.patch()));
            blob.iter().flat_map(|blob| blob.jobs.keys()).map(|input| input.index()).collect()
        }
    }
}

/// The first of `names` that no unchanged object reads directly, in a section
/// the link kept: for each, those that name it are read one by one, in the
/// link's order, up to the first that does.
fn first_unread<'n>(
    par: &bald_par::Par,
    image: &Image<'_>,
    machine: bald_elf_replace_arch::Machine,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    names: &[&'n [u8]],
) -> Option<&'n [u8]> {
    if names.is_empty() {
        return None;
    }
    let mut left: FxHashSet<&[u8]> = names.iter().copied().collect();
    // One laid out again keeps the sections it had.
    for c in changed {
        if let Some(was) = &c.old.was {
            let read = directly(par, image, machine, &c.object, &left, &|section| was.contains_key(&section));
            left.retain(|name| !read.contains(name));
        }
    }
    if left.is_empty() {
        return None;
    }
    let tables = shelf.holding(par, &left.iter().map(|name| name.to_vec()).collect());
    // What each object read so far reads of the names, by its bytes' address.
    let mut known: FxHashMap<usize, FxHashSet<&[u8]>> = FxHashMap::default();
    let read_by = |recorded: &str, data: &[u8]| {
        let key = bald_elf_replace_old::stable(recorded);
        if changed.iter().any(|c| c.key == key && c.old.present.is_none()) {
            return FxHashSet::default();
        }
        let kept = kept_sections(par, shelf, &key);
        let object = Object::parse(par, data);
        object.map_or_else(
            |_| FxHashSet::default(),
            |object| directly(par, image, machine, &object, &left, &|section| kept.contains(&section)),
        )
    };
    names.iter().copied().filter(|name| left.contains(name)).find(|name| {
        let one = std::iter::once(name.to_vec()).collect();
        // An input unreadable for another name does not matter to this one.
        let users = tables.users(par, &one).or_else(|| shelf.holding(par, &one).users(par, &one));
        !users.into_iter().flatten().any(|(recorded, data)| {
            known.entry(data.as_ptr() as usize).or_insert_with(|| read_by(&recorded, data)).contains(name)
        })
    })
}
