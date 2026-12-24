//! GNU ld names a library given under `--as-needed` only if an object ahead of it asks for one of its names. What an
//! object behind it asks for binds to a library that is named, but does not have it named.
use super::{Key, strong};
use bald_elf_replace::Changed;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL, STB_WEAK};
use rustc_hash::FxHashSet;

/// The names `object` refers to strongly.
pub(super) fn asks<'c>(object: &'c bald_elf_replace_object::Object<'_>) -> impl Iterator<Item = &'c [u8]> {
    let asks = |symbol: &bald_elf_replace_elf::Symbol| {
        symbol.shndx == u32::from(SHN_UNDEF) && symbol.binding() != STB_LOCAL && symbol.binding() != STB_WEAK
    };
    (object.symbols.iter().enumerate()).filter(move |(_, symbol)| asks(symbol)).map(|(i, _)| object.symbol_name(i))
}

/// The names that a patch recorded `object` to refer to strongly.
pub(super) fn asked(object: &bald_elf_replace_state::Object) -> impl Iterator<Item = &[u8]> {
    let weak: FxHashSet<&[u8]> = object.weak_undefined.iter().map(Vec::as_slice).collect();
    object.undefined.iter().map(Vec::as_slice).filter(move |name| !weak.contains(name))
}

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
    if changed.iter().any(|c| ahead(&c.key) && asks(&c.object).any(|name| names.contains(&key(name)))) {
        return true;
    }
    let edited: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let mut placed: FxHashSet<&str> = FxHashSet::default();
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        placed.insert(&object.key);
        let same = !edited.contains(object.key.as_str());
        if same && ahead(&object.key) && asked(object).any(|name| names.contains(&key(name))) {
            return true;
        }
    }
    // Most often one of the first records tells.
    shelf.loaded.index.iter().any(|(path, entry)| {
        entry.meta().iter().any(|m| strong(m) && names.contains(&(m.len, m.c)))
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
