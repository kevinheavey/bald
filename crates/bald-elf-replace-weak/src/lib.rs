//! What only the image can say of how its link binds a name: whether it
//! leaves a weak reference nothing defines to the loader, with a dynamic
//! symbol, or binds it to zero itself (the options and the target decide;
//! the image shows which they chose), and which shared-library variables
//! it holds copies of.
use bald_elf_replace::Changed;
use bald_elf_replace_elf::Symbol;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_types::{SHF_WRITE, SHN_UNDEF, STB_WEAK};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Fail where a changed object named a variable the image holds a copy of
/// and no longer reads it directly, and no unchanged object is known to
/// (`others`). A link copies a shared library's variable into the image only
/// while some object reads it without the GOT: without its last such read a
/// full link imports the variable instead, and what the object read before
/// the cache does not say.
pub fn copies_still_read(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'_>],
    named: &dyn Fn(&str, &[u8]) -> bool,
    others: &dyn Fn(&[u8]) -> bool,
) -> Result<(), String> {
    let machine = image.machine.ok_or("the image's machine is not re-placed")?;
    for name in image.copied_names(par)? {
        for c in changed.iter().filter(|c| c.old.present.is_none() && named(&c.key, name)) {
            let reads = directly(par, image, machine, &c.object, name, &|_| true) || others(name);
            if !reads {
                let name = String::from_utf8_lossy(name);
                return Err(format!("the last direct read of {name} may have gone, and its copy with it"));
            }
        }
    }
    Ok(())
}

/// Whether a section of `object` that `kept` takes reads `name` directly.
pub fn directly(
    par: &bald_par::Par,
    image: &Image<'_>,
    machine: bald_elf_replace_arch::Machine,
    object: &Object<'_>,
    name: &[u8],
    kept: &dyn Fn(usize) -> bool,
) -> bool {
    (0..object.elf.sections.len()).filter(|&section| kept(section)).any(|section| {
        let writable = object.elf.sections[section].flags & SHF_WRITE != 0;
        (object.applied_relocations_of(par, section, image.tls_calls).iter())
            .any(|rela| object.symbol_name(rela.sym as usize) == name && machine.reads_directly(rela.kind, !writable))
    })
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
/// bind either way, take a full link to decide.
pub fn published(
    par: &bald_par::Par,
    image: &Image<'_>,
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
    let (mut left, mut bound) = (0, 0);
    for name in symbols.iter().filter(unresolved).filter_map(|symbol| image.elf.symbol_name(table, *symbol)) {
        // The symbol table names an import with its version.
        let name = name.split(|&byte| byte == b'@').next().unwrap_or_default();
        if name.is_empty() {
            continue;
        }
        *(if imported.contains(name) { &mut left } else { &mut bound }) += 1;
    }
    match (left, bound) {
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

/// Whether an unchanged object reads `name` directly, in a section the link
/// kept: read one by one, in the link's order, up to the first that does.
pub fn read_directly(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    name: &[u8],
) -> bool {
    let Some(machine) = image.machine else { return false };
    // One laid out again keeps the sections it had.
    let again = |c: &Changed<'_>| {
        let kept = |was: &FxHashMap<usize, u64>| {
            directly(par, image, machine, &c.object, name, &|section| was.contains_key(&section))
        };
        c.old.was.as_ref().is_some_and(kept)
    };
    if changed.iter().any(again) {
        return true;
    }
    let tables = shelf.holding(par, &std::iter::once(name.to_vec()).collect());
    let users = tables.users(par, &std::iter::once(name.to_vec()).collect()).unwrap_or_default();
    users.into_iter().any(|(recorded, data)| {
        let key = bald_elf_replace_old::stable(&recorded);
        if changed.iter().any(|c| c.key == key && c.old.present.is_none()) {
            return false;
        }
        let kept: FxHashSet<usize> = match shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == key)) {
            Some(object) => match &object.present {
                Some(present) => present.iter().map(|&(i, _)| i as usize).collect(),
                None => object.placed.iter().map(|&(i, _)| i as usize).collect(),
            },
            None => {
                let entry = shelf.loaded.index.get(recorded.as_bytes());
                let blob = entry.and_then(|entry| bald_input_cache_fingerprint::decode_patch_blob(entry.patch()));
                blob.iter().flat_map(|blob| blob.jobs.keys()).map(|input| input.index()).collect()
            }
        };
        Object::parse(par, data)
            .is_ok_and(|object| directly(par, image, machine, &object, name, &|section| kept.contains(&section)))
    })
}
