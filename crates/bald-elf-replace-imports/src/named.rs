/// A cached name or a reference introduced by an earlier patch may bind.
pub(crate) fn may_reference(
    par: &bald_par::Par,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    names: &rustc_hash::FxHashSet<Vec<u8>>,
) -> bool {
    shelf.state.is_some_and(|state| {
        state.objects.iter().any(|object| object.undefined.iter().any(|name| names.contains(name)))
    }) || shelf.may_use(par, names)
}

/// [`may_reference`], or whether an object may define one of `strong` strongly.
pub(crate) fn may_meet(
    par: &bald_par::Par,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    names: &rustc_hash::FxHashSet<Vec<u8>>,
    strong: &rustc_hash::FxHashSet<Vec<u8>>,
) -> bool {
    shelf.state.is_some_and(|state| {
        state.objects.iter().any(|object| {
            object.undefined.iter().any(|name| names.contains(name))
                || object.names.iter().any(|name| !name.weak && strong.contains(&name.name))
        })
    }) || shelf.may_use_or_define(par, names, strong)
}

/// `previously_named` (`bald_elf_replace_complete`) for any of `keys`: the objects' names gathered once.
pub fn named_before<'k>(
    par: &bald_par::Par,
    shelf: &'k bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    keys: impl Iterator<Item = &'k str>,
) -> impl Fn(&[u8]) -> bool + 'k {
    before_and_limit(par, shelf, keys).0
}

/// The longest spelling also limits the unversioned part of any reference.
pub(super) fn before_and_limit<'k>(
    par: &bald_par::Par,
    shelf: &'k bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    keys: impl Iterator<Item = &'k str>,
) -> (impl Fn(&[u8]) -> bool + Sync + 'k, usize) {
    let (mut stated, mut cached) =
        (rustc_hash::FxHashSet::default(), rustc_hash::FxHashMap::<(u32, u64), Vec<u64>>::default());
    for key in keys {
        if let Some(record) = shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == key)) {
            stated.extend(
                record
                    .undefined
                    .iter()
                    .chain(record.names.iter().map(|n| &n.name))
                    .chain(&record.spare)
                    .map(Vec::as_slice),
            );
        } else if let Some(entry) = bald_elf_replace_old::recorded(par, shelf.loaded, key) {
            entry.meta().iter().for_each(|meta| cached.entry((meta.len, meta.h)).or_default().push(meta.c));
        }
    }
    let longest = stated
        .iter()
        .map(|name| name.len())
        .chain(cached.keys().map(|(len, _)| *len as usize))
        .max()
        .unwrap_or_default();
    let keys = shelf.keys;
    let held = move |name: &[u8]| {
        // (The second hash only of a name the first one finds.)
        let hashed = || {
            let first = u32::try_from(name.len()).ok().map(|len| (len, bald_input_name::name_bytes_hash(name)));
            let found = first.and_then(|first| cached.get(&first));
            found.is_some_and(|confirms| confirms.contains(&bald_input_name::name_confirm(keys, name)))
        };
        stated.contains(name) || (!cached.is_empty() && hashed())
    };
    (held, longest)
}

/// Whether one of the objects `keys` defined a name in the link, or as a patch placed it last. The image lacks a
/// definition that lost or that the link collected.
pub(crate) fn defined_before<'k>(
    par: &bald_par::Par,
    shelf: &'k bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    keys: impl Iterator<Item = &'k str>,
) -> impl Fn(&[u8]) -> bool + 'k {
    let mut defined = rustc_hash::FxHashSet::default();
    for key in keys {
        if let Some(record) = shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == key)) {
            let names = record.names.iter().map(|name| &name.name).chain(&record.spare);
            defined.extend(names.map(|name| bald_input_name::name_confirm(shelf.keys, name)));
        } else if let Some(entry) = bald_elf_replace_old::recorded(par, shelf.loaded, key) {
            defined.extend(entry.meta().iter().filter(|m| m.flags & (1 << 20 | 256) != 0).map(|m| m.c));
        }
    }
    move |name| defined.contains(&bald_input_name::name_confirm(shelf.keys, name))
}

/// Whether an object defines one of `names` as the edit leaves it, in the image or not. A yes can be a collision.
pub(crate) fn defined_still(
    names: &rustc_hash::FxHashSet<(u64, u64, u32)>,
    hashes: impl Fn(&[u8]) -> (u64, u64, u32),
    changed: &[bald_elf_replace::Changed<'_>],
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
) -> bool {
    let mut known: rustc_hash::FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let now = changed.iter().flat_map(|c| (c.object.symbols.iter().enumerate()).map(move |(i, s)| (c, i, s)));
    let mut now = now.filter(|(.., s)| s.binding() != bald_elf_types::STB_LOCAL && s.in_section());
    let placed = shelf.state.iter().flat_map(|state| &state.objects).filter(|object| known.insert(&object.key));
    let mut placed = placed.flat_map(|object| object.names.iter().map(|name| &name.name).chain(&object.spare));
    if now.any(|(c, i, _)| names.contains(&hashes(c.object.symbol_name(i))))
        || placed.any(|name| names.contains(&hashes(name)))
    {
        return true;
    }
    shelf.loaded.index.iter().any(|(key, entry)| {
        entry.meta().iter().any(|m| m.flags & 1 << 20 != 0 && names.contains(&(m.h, m.c, m.len)))
            && std::str::from_utf8(key).is_ok_and(|key| !known.contains(bald_elf_replace_old::stable(key).as_str()))
    })
}
