//! Leaves out the aliases that only repeat another object's. Every C++
//! object with a vtable declares its destructors' aliases again, so a large
//! link has many times more aliases than names with one.
use crate::Alias;
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL};
use bald_pe_names::names::NameMap;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};

#[derive(Clone, Copy)]
struct First<'a> {
    at: u32,
    fallback: &'a [u8],
    search: u32,
    /// Whether every alias of the name is the same one, of a public fallback.
    same: bool,
}

/// Fewer aliases than this are quicker to go through than to sort out.
const FEW: usize = 4096;

/// Whether an alias is one of several of its name that [`distinct`] left.
pub(crate) type Several = bool;

/// `groups`' aliases in order, but of each name whose aliases are all the
/// same only the first. A choice among aliases by order, strength or
/// anti-dependency comes out alike, since repeating one changes none of them.
pub(crate) fn distinct<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    groups: Vec<Vec<Alias<'a>>>,
) -> Vec<(Alias<'a>, Several)> {
    let count: usize = groups.iter().map(Vec::len).sum();
    if count < FEW || u32::try_from(count).is_err() {
        return groups.into_iter().flatten().map(|alias| (alias, true)).collect();
    }
    let aliases = bald_parallel_write::par_flatten(par, groups);
    let public = |alias: &Alias<'_>| {
        let target = &objects[alias.object].symbols.at(alias.target.index());
        target.storage_class == IMAGE_SYM_CLASS_EXTERNAL && target.section_number != IMAGE_SYM_ABSOLUTE
    };
    let named: Vec<Vec<_>> = (par.chunks(&aliases, FEW).enumerate())
        .map(|(chunk, aliases)| {
            let named = aliases.iter().enumerate().map(|(at, alias)| {
                let at = (chunk * FEW + at) as u32;
                (alias.name, First { at, fallback: alias.fallback, search: alias.search, same: public(alias) })
            });
            named.collect()
        })
        .collect();
    let firsts = NameMap::from_groups(par, &named, |first, next| {
        first.same &= next.same && first.search == next.search && first.fallback == next.fallback;
    });
    (par.iter(&aliases).enumerate())
        .filter_map(|(at, alias)| {
            let first = firsts.get(alias.name);
            let several = first.is_none_or(|first| !first.same);
            (several || first.is_some_and(|first| first.at as usize == at)).then_some((*alias, several))
        })
        .collect()
}
