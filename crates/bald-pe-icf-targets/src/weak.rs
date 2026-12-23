use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY, SymbolId};
use bald_pe_icf_types::Target;
use bald_pe_names::names::NameMap;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// A weak name and what it falls back to, if that is known to hold everywhere.
type Alias<'a> = (&'a [u8], Option<&'a [u8]>);

/// Whether ICF looks behind a weak `name`. Only C++ names, which no linker,
/// script or `__imp_` pointer defines.
fn followed(name: &[u8]) -> bool {
    name.starts_with(b"?")
}

/// Replace undefined C++ names with what they lead to as weak aliases.
///
/// MSVC's vtables name the destructor `??_E`, a weak alias of `??_G`. Without
/// this no such vtable equals another, nor does any code that names it.
///
/// Which alias wins when objects disagree depends on the kind of link, so
/// those names stay as they are, which only leaves code apart.
pub(crate) fn follow<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    definitions: &NameMap<'a, Target<'a>>,
    imports: &[bald_coff_archive::ShortImport],
    targets: &mut [Target<'a>],
) {
    if !par.iter(&*targets).any(|target| matches!(target, Target::Name(name) if followed(name)))
        || objects.iter().any(|object| bald_coff_types::is_arm64ec(object.header.machine))
    {
        return;
    }
    let found: Vec<Vec<Alias<'_>>> = par
        .iter(objects)
        .map(|object| {
            let aliases = object.symbols.iter().enumerate().filter_map(|(index, symbol)| {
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
                        public.then(|| object.symbol_name(fallback))
                    },
                );
                Some((name, fallback))
            });
            aliases.collect()
        })
        .collect();
    let mut fallbacks: FxHashMap<&[u8], Option<&[u8]>> = FxHashMap::default();
    for (name, fallback) in found.into_iter().flatten() {
        let known = fallbacks.entry(name).or_insert(fallback);
        if *known != fallback {
            *known = None;
        }
    }
    for import in imports {
        if let Some(fallback) = fallbacks.get_mut(import.name.as_slice()) {
            *fallback = None;
        }
    }
    par.iter_mut(targets).for_each(|target| {
        let Target::Name(mut name) = *target else { return };
        for _ in 0..=fallbacks.len() {
            if let Some(&definition) = definitions.get(name) {
                *target = definition;
                return;
            }
            let Some(&Some(next)) = fallbacks.get(name) else { return };
            name = next;
        }
    });
}
