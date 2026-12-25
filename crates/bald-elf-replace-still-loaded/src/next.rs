//! Whether a member that the link did not load is the next to define a name that an object loses.
use crate::{DEFINED, Entry, Says, WEAK, archives, defined, says};
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_input_name::name_confirm;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::FxHashSet;

/// Whether an archive has one of the names `lost` (hashes), which something still asks for and nothing in the link defines
/// now. The link loads the member then, whether it collects what asks or not, and what else the member defines can win
/// over a library's definition. A name that the `image` has is looked for in the archives anyway when it goes.
pub fn defines(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    lost: &FxHashSet<u64>,
) -> Result<bool, String> {
    let hash = |name: &[u8]| name_confirm(shelf.keys, name);
    let (mut asked, mut held): (FxHashSet<u64>, FxHashSet<u64>) = Default::default();
    let mut newer: FxHashSet<&str> = FxHashSet::default();
    for c in changed {
        newer.insert(&c.key);
        for (name, says) in says(c) {
            let hash = hash(name);
            if lost.contains(&hash) {
                match says {
                    Says::Asks => asked.insert(hash),
                    Says::Defines => held.insert(hash),
                };
            }
        }
    }
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        if newer.insert(&object.key) {
            let weak: FxHashSet<&[u8]> = object.weak_undefined.iter().map(Vec::as_slice).collect();
            let asks = object.undefined.iter().map(Vec::as_slice).filter(|name| !weak.contains(name));
            asked.extend(asks.map(hash).filter(|hash| lost.contains(hash)));
            held.extend(defined(object).map(hash).filter(|hash| lost.contains(hash)));
        }
    }
    let bits = lost.iter().fold(0u64, |bits, hash| bits | 1 << (hash % 64));
    let entries: Vec<Entry<'_>> = shelf.loaded.index.iter().collect();
    let said: Vec<(u64, u32)> = (par.iter(&entries))
        .flat_map_iter(|(key, entry)| {
            let of_lost = |m: &&GsymMeta| bits >> (m.c % 64) & 1 != 0 && lost.contains(&m.c);
            let said: Vec<(u64, u32)> = entry.meta().iter().filter(of_lost).map(|m| (m.c, m.flags)).collect();
            let known = || std::str::from_utf8(key).is_ok_and(|key| newer.contains(stable(key).as_str()));
            if said.is_empty() || known() { Vec::new() } else { said }
        })
        .collect();
    for (hash, flags) in said {
        if flags & DEFINED != 0 {
            held.insert(hash);
        } else if flags & (WEAK | GsymMeta::GROUPED_DEFINITION) == 0 {
            asked.insert(hash);
        }
    }
    asked.retain(|hash| !held.contains(hash));
    if asked.is_empty() {
        return Ok(false);
    }
    // (No member that the link selected defines one.)
    let mut names: FxHashSet<&[u8]> = FxHashSet::default();
    for path in archives(shelf) {
        let data = shelf.others.mapped(shelf.others.now(path)).1.ok_or_else(|| format!("{path} is unreadable"))?;
        let Some(symbols) = bald_ar::gnu_symbols(data) else { return Ok(true) };
        names.extend(symbols.map(|(name, _)| name).filter(|name| asked.contains(&hash(name))));
    }
    let had = image.globals(par, &names);
    Ok(names.iter().any(|name| !had.contains_key(*name)))
}
