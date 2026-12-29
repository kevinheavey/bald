//! GNU ld names a library given under `--as-needed` only if an object ahead of it asks for one of its names. What an
//! object behind it asks for binds to a library that is named, but does not have it named.
use super::Key;
use bald_elf_replace::Changed;
use bald_elf_replace_demand::{archive::strong_reference, requests, strong_requests};
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use rustc_hash::FxHashSet;

/// Whether an object ahead of `place` on the command line refers strongly to one of `names`, as the edit leaves it.
/// A member of an archive is where its archive is.
pub(super) fn wanted(
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    names: &FxHashSet<Key>,
    key: impl Fn(&[u8]) -> Key,
    place: usize,
) -> bool {
    let ahead = |object: &str| {
        let member = object.ends_with(')').then(|| object.rsplit_once('(')).flatten();
        let at = member.map_or_else(|| shelf.order.get(object).copied(), |(archive, _)| shelf.place(archive));
        at.is_some_and(|at| at < place)
    };
    if changed.iter().any(|c| ahead(&c.key) && requests(&c.object).any(|name| names.contains(&key(name)))) {
        return true;
    }
    let edited: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let mut placed: FxHashSet<&str> = FxHashSet::default();
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        placed.insert(&object.key);
        let same = !edited.contains(object.key.as_str());
        if same && ahead(&object.key) && strong_requests(object).any(|name| names.contains(&key(name))) {
            return true;
        }
    }
    // Most often one of the first records tells.
    shelf.loaded.index.iter().any(|(path, entry)| {
        entry.meta().iter().any(|m| strong_reference(m) && names.contains(&(m.len, m.c)))
            && std::str::from_utf8(path).map(stable).is_ok_and(|object| {
                !edited.contains(object.as_str()) && !placed.contains(object.as_str()) && ahead(&object)
            })
    })
}

/// Whether a linker script among the link's inputs may name the library at `path` under `AS_NEEDED`.
fn optional_in_a_script(par: &bald_par::Par, shelf: &Shelf<'_, '_, '_>, path: &str) -> Result<bool, String> {
    let file = path.rsplit('/').next().unwrap_or(path);
    let named = |word: &str| word.starts_with("-l") || word.rsplit('/').next() == Some(file);
    let optional = |data: &[u8]| {
        let is_script = ![&b"\x7fELF"[..], b"!<"].iter().any(|magic| data.starts_with(magic));
        is_script
            && String::from_utf8_lossy(data)
                .split_once("AS_NEEDED")
                .is_some_and(|(_, rest)| rest.split(|c: char| c.is_whitespace() || "(),\"".contains(c)).any(named))
    };
    Ok(shelf.others.all(par)?.iter().any(|(_, data)| data.is_some_and(optional)))
}

/// Whether GNU ld names the library at `path` though nothing asks for one of its names.
pub(super) fn always_named(par: &bald_par::Par, shelf: &Shelf<'_, '_, '_>, path: &str) -> Result<bool, String> {
    Ok(shelf.asked_outright(path) && !optional_in_a_script(par, shelf, path)?)
}
