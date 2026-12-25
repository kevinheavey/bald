use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY, SymbolId};
use bald_pe_icf_types::Target;
use bald_pe_names::names::NameMap;
use rayon::prelude::*;

/// A weak name and what it falls back to, if that is known to hold everywhere.
type Alias<'a> = (&'a [u8], Option<&'a [u8]>);

/// Whether ICF looks behind a weak `name`. Only C++ names, which no linker,
/// script or `__imp_` pointer defines.
pub(crate) fn followed(name: &[u8]) -> bool {
    name.starts_with(b"?")
}

/// What undefined C++ names lead to as weak aliases.
///
/// MSVC's vtables name the destructor `??_E`, a weak alias of `??_G`. Without
/// this no such vtable equals another, nor does any code that names it.
///
/// Which alias wins when objects disagree depends on the kind of link, so
/// those names stay as they are, which only leaves code apart.
pub(crate) fn aliases<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    definitions: &NameMap<'a, Target<'a>>,
    imports: &[bald_coff_archive::ShortImport],
) -> NameMap<'a, Target<'a>> {
    if objects.iter().any(|object| bald_coff_types::is_arm64ec(object.header.machine)) {
        return NameMap::from_groups(par, &[], |_, _| {});
    }
    let found: Vec<Vec<Alias<'_>>> = par
        .iter(objects)
        .map(|object| {
            // Weak externals, and COMMON symbols, which few objects have.
            let index = object.symbol_index();
            let common = object.externals().iter().filter(|_| index.common).filter(|e| e.common_size().is_some());
            let mut symbols: Vec<u32> =
                common.map(|external| external.index).chain(index.weaks.iter().copied()).collect();
            symbols.sort_unstable();
            let aliases = symbols.into_iter().filter_map(|index| {
                let (index, symbol) = (index as usize, &object.symbols.at(index as usize));
                let weak = object.weak_external(SymbolId::from_usize_unchecked(index));
                if weak.is_none() && symbol.common_size().is_none() {
                    return None;
                }
                let name = Some(object.symbol_name(symbol)).filter(|name| followed(name))?;
                // A common symbol defines the name, so it has no fallback.
                let fallback = weak.filter(|&(_, search)| search != IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY).and_then(
                    |(fallback, _)| {
                        let fallback = object.symbols.get(fallback.index())?;
                        let public = fallback.storage_class == IMAGE_SYM_CLASS_EXTERNAL;
                        public.then(|| object.symbol_name(&fallback))
                    },
                );
                Some((name, fallback))
            });
            aliases.collect()
        })
        .collect();
    let mut fallbacks: NameMap<'_, Option<&[u8]>> = NameMap::from_groups(par, &found, |known, fallback| {
        if *known != fallback {
            *known = None;
        }
    });
    for import in imports {
        fallbacks.remove(import.name.as_slice());
    }
    let names = fallbacks.len();
    let undefined: Vec<&[u8]> = fallbacks.entries().map(|(name, _)| name).collect();
    let found = par.iter(&undefined).filter_map(|&weak| {
        let mut name = weak;
        for _ in 0..=names {
            if let Some(&definition) = definitions.get(name) {
                return Some((weak, definition));
            }
            name = (*fallbacks.get(name)?)?;
        }
        None
    });
    NameMap::from_groups(par, &[found.collect()], |_, _| {})
}
