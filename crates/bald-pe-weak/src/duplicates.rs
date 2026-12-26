use crate::{Alias, distinct::distinct};
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_warning::Warning;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};

/// Diagnose incompatible weak defaults from different objects, taking strong
/// definitions and the active linker's order-dependent search rules into account.
pub fn definitions(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    msvc: bool,
    live: impl Fn(usize, usize) -> bool + Sync,
) -> Vec<Warning> {
    #[derive(PartialEq)]
    enum Target<'a> {
        External(&'a [u8]),
        /// The object, and the symbol in it.
        Local(usize, usize),
    }
    let is_weak =
        |symbol: &bald_coff_types::Symbol| symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL;
    // Only names with a weak definition are looked up: hashing millions of
    // strong names serially is expensive. The same alias in every object that
    // has one conflicts with nothing.
    let weak: Vec<Vec<Alias<'_>>> = (par.iter(objects).enumerate())
        .map(|(oi, object)| {
            let weaks = object.symbol_index().weaks.iter();
            weaks.filter_map(|&index| Alias::at(object, oi, index as usize).ok().flatten()).collect()
        })
        .collect();
    let weak = distinct(par, objects, weak);
    let mut first = FxHashMap::default();
    // Conflicting defaults first: hardly any link has one, and only for one do
    // strong definitions matter.
    let mut conflicts: Vec<(usize, &[u8])> = Vec::new();
    // A name with one alias has nothing to conflict with.
    for (Alias { name, object: oi, target, search, .. }, _) in weak.into_iter().filter(|&(_, several)| several) {
        if !msvc && search == bald_coff_types::IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY {
            continue;
        }
        let object = &objects[oi];
        let fallback = &object.symbols.at(target.index());
        // A weak default that is itself weak names the same global as
        // any other object's default of that name.
        let target = if fallback.storage_class == IMAGE_SYM_CLASS_EXTERNAL || is_weak(fallback) {
            Target::External(object.symbol_name(fallback))
        } else {
            Target::Local(oi, target.index())
        };
        if let Some(previous) = first.get_mut(name) {
            if bald_coff_types::conflicting_weak_default(previous, (target, search), msvc) {
                conflicts.push((oi, name));
            }
        } else {
            first.insert(name, (target, search));
        }
    }
    if conflicts.is_empty() {
        return Vec::new();
    }
    let names: FxHashSet<&[u8]> = conflicts.iter().map(|&(_, name)| name).collect();
    // The first object that defines each strongly, if any. An object's own
    // definitions precede its weak records; those of later objects cannot
    // undo a duplicate.
    let strong: Vec<(usize, &[u8])> = par
        .iter(objects)
        .enumerate()
        .flat_map_iter(|(oi, object)| {
            let (names, live) = (&names, &live);
            (object.externals().iter())
                .filter(move |symbol| {
                    symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE
                        || symbol.common_size().is_some()
                        || symbol.section_number > 0 && live(oi, symbol.section_number as usize - 1)
                })
                .map(move |symbol| (oi, object.symbol_name_of(symbol.index)))
                .filter(move |(_, name)| names.contains(name))
        })
        .collect();
    let mut defined = FxHashMap::default();
    for (oi, name) in strong {
        defined.entry(name).or_insert(oi);
    }
    (conflicts.into_iter())
        .filter(|(oi, name)| defined.get(name).is_none_or(|definer| definer > oi))
        .map(|(oi, name)| Warning::DuplicateWeak {
            symbol: String::from_utf8_lossy(name).into_owned(),
            file: objects[oi].name.to_string(),
        })
        .collect()
}
