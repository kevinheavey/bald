/// GNU ld roots every `-u` definition for --gc-sections. LLD's MinGW
/// driver passes `-u` as /includeoptional, which roots library members only.
/// A name is paired with `true` when a plain object defines it: lld-link's
/// /INCLUDEGLOB roots such a definition as /INCLUDE does.
#[inline(always)]
pub fn driver_optional_includes<'a>(
    par: &bald_par::Par,
    lld: bool,
    requested: &'a [String],
    undefined: impl Iterator<Item = &'a [u8]>,
    globs: &[String],
    datas: &[&[u8]],
) -> Result<Vec<(Vec<u8>, bool)>> {
    let optional: Vec<&[u8]> = requested.iter().map(String::as_bytes).chain(undefined).collect();
    let object_roots = if lld { &[][..] } else { &optional[requested.len()..] };
    optional_roots(par, (&optional, object_roots), globs, datas)
}

/// Names defined by a library or matched by `/INCLUDEGLOB`, and the
/// `object_roots` (GNU ld's `-u`) that a plain object defines.
pub fn optional_includes(
    par: &bald_par::Par,
    optional: (&[&[u8]], &[&[u8]]),
    globs: &[String],
    datas: &[&[u8]],
) -> Result<Vec<Vec<u8>>> {
    Ok(optional_roots(par, optional, globs, datas)?.into_iter().map(|(name, _)| name).collect())
}

fn optional_roots(
    par: &bald_par::Par,
    (optional, object_roots): (&[&[u8]], &[&[u8]]),
    globs: &[String],
    datas: &[&[u8]],
) -> Result<Vec<(Vec<u8>, bool)>> {
    if optional.is_empty() && globs.is_empty() {
        return Ok(Vec::new());
    }
    let patterns: Vec<_> = globs.iter().map(|glob| bald_symbol_pattern::Pattern::parse(glob)).collect();
    // A default library can have hundreds of thousands of names. Only
    // track the exact requests, in addition to actual pattern matches.
    let mut library: rustc_hash::FxHashMap<_, _> = optional.iter().map(|&name| (name, false)).collect();
    let mut matched = Vec::new();
    let mut seen = rustc_hash::FxHashMap::<Vec<u8>, usize>::default();
    // An object's definition wins over a library's, wherever the library is.
    let mut consider = |name: &[u8], root: bool, object: bool, matched: &mut Vec<(Vec<u8>, bool)>| {
        if root || patterns.iter().any(|pattern| pattern.matches(name)) {
            match seen.entry(name.to_vec()) {
                std::collections::hash_map::Entry::Occupied(at) => matched[*at.get()].1 |= object,
                std::collections::hash_map::Entry::Vacant(at) => {
                    at.insert(matched.len());
                    matched.push((name.to_vec(), object));
                }
            }
        }
    };
    for data in datas {
        if coff_archive::is_archive(data) {
            for (name, _) in coff_archive::Archive::parse(par, data)?.index {
                if let Some(found) = library.get_mut(name) {
                    *found = true;
                }
                consider(name, false, false, &mut matched);
            }
        } else if (!patterns.is_empty() || !object_roots.is_empty())
            && bald_coff::is_coff(data)
            && let Ok(object) = bald_coff::CoffObject::parse("", data)
        {
            for symbol in &object.symbols {
                if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0 {
                    let name = object.symbol_name(symbol);
                    consider(name, object_roots.contains(&name), true, &mut matched);
                }
            }
        }
    }
    let mut includes: Vec<(Vec<u8>, bool)> =
        optional.iter().copied().filter(|name| library[*name]).map(|name| (name.to_vec(), false)).collect();
    includes.extend(matched);
    Ok(includes)
}
