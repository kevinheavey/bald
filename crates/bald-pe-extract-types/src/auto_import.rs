use crate::names::ArchiveNames;
use rayon::prelude::*;
use std::borrow::Cow;

/// Each `__imp_` name's bare spelling and slot, as `(public, slot)` pairs.
pub fn aliases(names: &mut ArchiveNames<'_>) -> Vec<(usize, usize)> {
    aliases_paired(names, &[])
}

/// [`aliases`], given some `__imp_` IDs' bare IDs (`usize::MAX`: unknown).
pub fn aliases_paired(names: &mut ArchiveNames<'_>, bare_of: &[usize]) -> Vec<(usize, usize)> {
    // Intern bare spellings up front, including names first referenced by
    // a lazy member, so selecting members needs no additional symbol scans.
    // The lookups, one per import of every import library, run in parallel.
    let imports = names.import_names().collect::<Vec<_>>();
    let looked: Vec<_> = bald_par::temp_root(|par| {
        par.into_iter(imports)
            .map(|(slot, name)| {
                let public = &name[6..];
                if let Some(&bare) = bare_of.get(slot).filter(|&&bare| bare != usize::MAX) {
                    return (slot, name, 0, Some(bare)); // Paired: no hash needed.
                }
                let hash = ArchiveNames::hash(public);
                (slot, name, hash, names.lookup_hashed(public, hash))
            })
            .map(|(slot, name, hash, found)| match found {
                Some(public) => (slot, Ok(public)),
                None => {
                    let public = match name {
                        Cow::Borrowed(bytes) => Cow::Borrowed(&bytes[6..]),
                        Cow::Owned(bytes) => Cow::Owned(bytes[6..].to_vec()),
                    };
                    (slot, Err((public, hash)))
                }
            })
            .collect()
    });
    let mut aliases = Vec::with_capacity(looked.len());
    let mut missing = Vec::new();
    for (slot, found) in looked {
        match found {
            Ok(public) => aliases.push((public, slot)),
            Err(public) => missing.push((slot, public)),
        }
    }
    for (slot, (public, hash)) in missing {
        // Distinct import spellings have distinct bare names. Nothing added
        // after the first lookup can have inserted another missing name.
        aliases.push((names.insert_missing_hashed(public, hash), slot));
    }
    aliases
}
