/// GNU ld roots every `-u` definition for --gc-sections. LLD's MinGW
/// driver passes `-u` as /includeoptional, which roots library members only.
#[inline(always)]
pub fn driver_optional_includes<'a>(
    par: &bald_par::Par,
    lld: bool,
    requested: &'a [String],
    undefined: impl Iterator<Item = &'a [u8]>,
    globs: &[String],
    datas: &[&[u8]],
) -> Result<Vec<Vec<u8>>> {
    let optional: Vec<&[u8]> = requested.iter().map(String::as_bytes).chain(undefined).collect();
    let object_roots = if lld { &[][..] } else { &optional[requested.len()..] };
    optional_includes(par, (&optional, object_roots), globs, datas)
}

/// Names defined by a library or matched by `/INCLUDEGLOB`, and the
/// `object_roots` (GNU ld's `-u`) that a plain object defines.
pub fn optional_includes(
    par: &bald_par::Par,
    (optional, object_roots): (&[&[u8]], &[&[u8]]),
    globs: &[String],
    datas: &[&[u8]],
) -> Result<Vec<Vec<u8>>> {
    if optional.is_empty() && globs.is_empty() {
        return Ok(Vec::new());
    }
    let patterns: Vec<_> = globs.iter().map(|glob| bald_symbol_pattern::Pattern::parse(glob)).collect();
    let mut library = rustc_hash::FxHashSet::default();
    let mut matched = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();
    let mut consider = |name: &[u8], root: bool, matched: &mut Vec<Vec<u8>>| {
        if (root || patterns.iter().any(|pattern| pattern.matches(name))) && seen.insert(name.to_vec()) {
            matched.push(name.to_vec());
        }
    };
    for data in datas {
        if coff_archive::is_archive(data) {
            for (name, _) in coff_archive::Archive::parse(par, data)?.index {
                library.insert(name.to_vec());
                consider(name, false, &mut matched);
            }
        } else if (!patterns.is_empty() || !object_roots.is_empty())
            && bald_coff::is_coff(data)
            && let Ok(object) = bald_coff::CoffObject::parse("", data)
        {
            for symbol in &object.symbols {
                if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0 {
                    let name = object.symbol_name(symbol);
                    consider(name, object_roots.contains(&name), &mut matched);
                }
            }
        }
    }
    let mut includes: Vec<Vec<u8>> =
        optional.iter().copied().filter(|name| library.contains(*name)).map(<[u8]>::to_vec).collect();
    includes.extend(matched);
    Ok(includes)
}
