//! The anti-dependency aliases lld-link adds in an ARM64EC link for an x64
//! object's undefined function names (`ObjFile::createUndefined`): x64 code
//! calling `f` reaches ARM64EC function `#f` when nothing defines `f`.

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_SYM_CLASS_EXTERNAL, is_arm64ec};
use rustc_hash::FxHashMap;

/// Each (`f`, `#f`) an x64 object's undefined `f` aliases, where an ARM64EC
/// object defines `#f`, in input order. Only a link with both x64 and ARM64EC
/// objects, an ARM64EC one, has any: other links pay one pass over the
/// objects' headers. As a COFF weak alias, a real definition of `f` wins.
pub fn x64_aliases<'a>(objects: &'a [CoffObject<'a>]) -> Vec<(&'a [u8], &'a [u8])> {
    if !objects.iter().any(|object| object.header.machine == IMAGE_FILE_MACHINE_AMD64)
        || !objects.iter().any(|object| is_arm64ec(object.header.machine))
    {
        return Vec::new();
    }
    x64_aliases_in_ec_link(objects)
}

#[cold]
fn x64_aliases_in_ec_link<'a>(objects: &'a [CoffObject<'a>]) -> Vec<(&'a [u8], &'a [u8])> {
    // The ARM64EC functions' spellings, by their plain names.
    let mut functions: FxHashMap<Vec<u8>, &'a [u8]> = FxHashMap::default();
    for object in objects.iter().filter(|object| is_arm64ec(object.header.machine)) {
        for symbol in object.symbols.iter().filter(|symbol| defined(symbol)) {
            let name = object.symbol_name(symbol);
            if bald_pe_arm64ec_names::is_mangled(name)
                && let Some(plain) = bald_pe_arm64ec_names::demangled(name)
            {
                functions.entry(plain).or_insert(name);
            }
        }
    }
    let mut aliases = Vec::new();
    if functions.is_empty() {
        return aliases;
    }
    let mut seen = rustc_hash::FxHashSet::default();
    for object in objects.iter().filter(|object| object.header.machine == IMAGE_FILE_MACHINE_AMD64) {
        for symbol in &object.symbols {
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number != 0 || symbol.value != 0 {
                continue;
            }
            let name = object.symbol_name(symbol);
            if let Some(&function) = functions.get(name)
                && seen.insert(name)
            {
                aliases.push((name, function));
            }
        }
    }
    aliases
}

fn defined(symbol: &bald_coff_types::Symbol) -> bool {
    symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0
}
