//! Imports that no shared library provides.
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL};
use rustc_hash::FxHashSet;

/// The global names `object` leaves undefined.
pub fn undefined<'a>(object: &'a bald_elf_replace_object::Object<'_>) -> impl Iterator<Item = &'a [u8]> {
    let global = |s: &bald_elf_replace_elf::Symbol| s.binding() != STB_LOCAL && s.shndx == u32::from(SHN_UNDEF);
    (0..object.symbols.len()).filter(move |&i| global(&object.symbols[i])).map(|i| object.symbol_name(i))
}

/// Fail where a changed object uses, or used, an import that no shared
/// library provides and that a full link may bind in another way.
///
/// Where the options let a strong reference stay undefined (`ignored`), a
/// full link writes zero for a position-dependent executable's pointers to
/// it, and keeps a slot only while a reference needs one: the loader refuses
/// to start a program with any other relocation against it. A weak one's
/// pointers in such an executable are zero too.
pub fn unprovided(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'_>],
    shelf: &Shelf<'_, '_, '_>,
    ignored: bool,
) -> Result<(), String> {
    if image.pie && !ignored {
        return Ok(());
    }
    let mut imports = image.imports(par, &image.import_names(par));
    // Only a library gives a name a version.
    imports.retain(|_, import| {
        let concerned = if import.weak { !image.pie } else { ignored };
        concerned && matches!(image.import_version(import.index), Ok(None))
    });
    if imports.is_empty() {
        return Ok(());
    }
    let whole = changed.iter().filter(|c| c.old.present.is_none());
    let before = bald_elf_replace_imports::named::named_before(par, shelf, whole.map(|c| c.key.as_str()));
    let strong = imports.iter().filter(|(name, import)| !import.weak && before(name));
    let mut asked: FxHashSet<Vec<u8>> = strong.map(|(name, _)| name.clone()).collect();
    let pointer = image.machine.map(|machine| machine.kinds().symbolic);
    for c in changed {
        let mut weak = false;
        for (name, import) in undefined(&c.object).filter_map(|name| Some((name, imports.get(name)?))) {
            if import.weak {
                weak = true;
            } else {
                asked.insert(name.to_vec());
            }
        }
        for section in (0..c.object.elf.sections.len()).filter(|&section| weak && c.object.allocated(section)) {
            let pointers = c.object.relocations_of(par, section).into_iter().filter(|r| Some(r.kind) == pointer);
            let names = pointers.map(|r| c.object.symbol_name(r.sym as usize));
            asked.extend(names.filter(|name| imports.contains_key(*name)).map(<[u8]>::to_vec));
        }
    }
    if asked.is_empty() {
        return Ok(());
    }
    let provided = shelf.others.dsos(par, &asked)?.defined;
    match asked.iter().filter(|name| !provided.contains_key(*name)).min() {
        Some(name) => Err(format!("nothing defines {}, which the image imports", String::from_utf8_lossy(name))),
        None => Ok(()),
    }
}
