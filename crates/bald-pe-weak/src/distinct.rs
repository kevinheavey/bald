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
    if count < FEW {
        return groups.into_iter().flatten().map(|alias| (alias, true)).collect();
    }
    let aliases = bald_parallel_write::par_flatten(par, groups);
    if u32::try_from(aliases.len()).is_err() {
        return aliases.into_iter().map(|alias| (alias, true)).collect();
    }
    let firsts = firsts(par, objects, &aliases);
    (par.iter(&aliases).enumerate()).filter_map(|(at, alias)| unless_repeated(&firsts, at, alias)).collect()
}

/// The alias number `at`, if it isn't a repetition of an earlier one.
fn unless_repeated<'a>(firsts: &NameMap<'a, First<'a>>, at: usize, alias: &Alias<'a>) -> Option<(Alias<'a>, Several)> {
    match firsts.get(alias.name) {
        Some(first) if first.same => (first.at as usize == at).then_some((*alias, false)),
        _ => Some((*alias, true)),
    }
}

/// The first alias of each name, and whether all others repeat it.
fn firsts<'a>(par: &bald_par::Par, objects: &'a [CoffObject<'a>], aliases: &[Alias<'a>]) -> NameMap<'a, First<'a>> {
    let named: Vec<Vec<_>> = (par.chunks(aliases, FEW).enumerate())
        .map(|(chunk, aliases)| {
            let named = aliases.iter().enumerate().map(|(at, alias)| entry(objects, chunk * FEW + at, alias));
            named.collect()
        })
        .collect();
    by_name(par, &named)
}

/// What the alias number `at` says of its name alone.
fn entry<'a>(objects: &[CoffObject<'_>], at: usize, alias: &Alias<'a>) -> (&'a [u8], First<'a>) {
    let same = is_public(objects, alias);
    (alias.name, First { at: at as u32, fallback: alias.fallback, search: alias.search, same })
}

/// Whether other files see the fallback, which isn't a number.
fn is_public(objects: &[CoffObject<'_>], alias: &Alias<'_>) -> bool {
    let target = &objects[alias.object].symbols.at(alias.target.index());
    target.storage_class == IMAGE_SYM_CLASS_EXTERNAL && target.section_number != IMAGE_SYM_ABSOLUTE
}

/// Each name's first entry, `same` if all entries of the name are and agree.
fn by_name<'a>(par: &bald_par::Par, named: &[Vec<(&'a [u8], First<'a>)>]) -> NameMap<'a, First<'a>> {
    NameMap::from_groups(par, named, |first, next| {
        first.same &= next.same && first.search == next.search && first.fallback == next.fallback;
    })
}
