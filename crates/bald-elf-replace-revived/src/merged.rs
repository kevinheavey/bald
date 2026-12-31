//! A weak string that a link merged with other objects', in an object that has been patched.
//!
//! No range of the image is such an object's own, so its record has the name among those without a place. The first edit of
//! the object looks whether it still has the string (`bald_elf_replace_old::from_cache`). This does so for the later ones.
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::{order_of, recorded};
use bald_elf_types::STB_WEAK;
use bald_input_name::name_key;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

type Key = (u32, u64, u64);

fn key(meta: &GsymMeta) -> Key {
    (meta.len, meta.h, meta.c)
}

/// Whether what the image has of a name, at an address, is in a section that a patch or the link laid out for an object. A
/// merged string is in none.
fn laid_out(
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    entries: &[&bald_input_cache_format::EntryView<'_>],
    (name, address, wanted): (&[u8], u64, &Key),
) -> bool {
    let patched = shelf.state.iter().flat_map(|state| &state.objects);
    if patched.flat_map(|object| &object.names).any(|held| held.name == name && held.address.0 == address) {
        return true;
    }
    let Some(at) = image.elf.offset_of(address) else { return false };
    let defines = |entry: &&&bald_input_cache_format::EntryView<'_>| {
        entry.meta().iter().any(|meta| meta.flags & 1 << 20 != 0 && key(meta) == *wanted)
    };
    entries.iter().filter(defines).any(|entry| {
        let blob = bald_input_cache_fingerprint::decode_patch_blob(entry.patch());
        blob.is_some_and(|blob| blob.jobs.values().any(|&(start, size)| start <= at && at < start + size))
    })
}

/// Fail if an edited object that a patch laid out before no longer has a weak string that the image may have from it.
pub fn check(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
) -> Result<(), String> {
    let Some(state) = shelf.state else { return Ok(()) };
    for c in changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none()) {
        let Some(record) = state.objects.iter().find(|object| object.key == c.key) else { continue };
        if record.spare.is_empty() {
            continue;
        }
        let Some(entry) = recorded(par, shelf.loaded, &c.key) else { continue };
        // Most of the names are inline functions', each in a group.
        let alone = |meta: &&GsymMeta| meta.flags & (1 << 20 | GsymMeta::GROUPED_DEFINITION) == 1 << 20;
        let alone: FxHashSet<Key> = entry.meta().iter().filter(alone).map(key).collect();
        let names: FxHashMap<&[u8], Key> = (record.spare.iter())
            .filter(|name| !c.old.globals.contains_key(name.as_slice()))
            .map(|name| (name.as_slice(), name_key(shelf.keys, name)))
            .filter(|(_, key)| alone.contains(key))
            .collect();
        let entries: Vec<_> = shelf.loaded.index.values().collect();
        let own = order_of(entry);
        let merged = std::cell::LazyCell::new(|| bald_elf_replace_merged::Merged::of(par, c.object.elf.data));
        for (name, symbol) in image.globals(par, &names.keys().copied().collect()) {
            let (Some(symbol), Some(wanted)) = (symbol, names.get(name.as_slice())) else { continue };
            if symbol.binding() != STB_WEAK
                || merged.as_ref().is_some_and(|merged| merged.keeps(&name, &image.elf, symbol))
            {
                continue;
            }
            // The link lays out most definitions (an inline function that another object has too) in a section of their own.
            if laid_out(image, shelf, &entries, (&name, symbol.value, wanted)) {
                continue;
            }
            // The image has the string of the first object that defines it.
            let first = |other: &&bald_input_cache_format::EntryView<'_>| {
                other.meta().iter().any(|meta| meta.flags & 1 << 20 != 0 && key(meta) == *wanted)
                    && order_of(other).zip(own).is_some_and(|(other, own)| other < own)
            };
            if !par.iter(&entries).any(first) {
                let name = String::from_utf8_lossy(&name);
                return Err(format!("{name}, which an edited object defined, is a string that others may share"));
            }
        }
    }
    Ok(())
}
