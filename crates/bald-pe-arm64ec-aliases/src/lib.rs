//! The aliases an ARM64EC link resolves names through, as lld-link does:
//! x64 code calling `f` reaches ARM64EC function `#f` when nothing defines
//! `f` (`ObjFile::createUndefined` adds an anti-dependency), and a reference
//! to `EXP+f` reaches the export thunk of hybrid patchable function
//! `f$hp_target`, which /OPT:REF keeps (`createECExportThunks`).

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_SYM_CLASS_EXTERNAL, is_arm64ec};
use rustc_hash::FxHashMap;

/// The suffix of a hybrid patchable function's ARM64EC body.
const HP_TARGET: &[u8] = b"$hp_target";
/// The prefix of an export thunk's name.
const EXPORT_THUNK: &[u8] = b"EXP+";

/// Each (`f`, `#f`) an x64 object's undefined `f` aliases, where an ARM64EC
/// object defines `#f`, and each (`EXP+f`, `f$hp_target`) an undefined
/// `EXP+f` aliases, in input order. The link writes `EXP+f`'s thunk, whose
/// definition replaces the alias, as a real definition of `f` replaces its.
/// Only a link with ARM64EC objects has any: other links pay one pass over
/// the objects' headers.
pub fn x64_aliases<'a>(objects: &'a [CoffObject<'a>]) -> Vec<(&'a [u8], &'a [u8])> {
    if !objects.iter().any(|object| is_arm64ec(object.header.machine)) {
        return Vec::new();
    }
    aliases_in_ec_link(objects)
}

#[cold]
fn aliases_in_ec_link<'a>(objects: &'a [CoffObject<'a>]) -> Vec<(&'a [u8], &'a [u8])> {
    // The ARM64EC functions' spellings by their plain names, and the hybrid
    // patchable functions' bodies by their export thunks' names.
    let mut functions: FxHashMap<Vec<u8>, &'a [u8]> = FxHashMap::default();
    let mut patchable: FxHashMap<Vec<u8>, &'a [u8]> = FxHashMap::default();
    for object in objects.iter().filter(|object| is_arm64ec(object.header.machine)) {
        for symbol in object.symbols.iter().filter(|symbol| defined(symbol)) {
            let name = object.symbol_name(symbol);
            if let Some(function) = name.strip_suffix(HP_TARGET) {
                patchable.entry([EXPORT_THUNK, function].concat()).or_insert(name);
            } else if bald_pe_arm64ec_names::is_mangled(name)
                && let Some(plain) = bald_pe_arm64ec_names::demangled(name)
            {
                functions.entry(plain).or_insert(name);
            }
        }
    }
    let mut aliases = Vec::new();
    if functions.is_empty() && patchable.is_empty() {
        return aliases;
    }
    let mut seen = rustc_hash::FxHashSet::default();
    for object in objects {
        let x64 = object.header.machine == IMAGE_FILE_MACHINE_AMD64;
        for symbol in &object.symbols {
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number != 0 || symbol.value != 0 {
                continue;
            }
            let name = object.symbol_name(symbol);
            let target = if name.starts_with(EXPORT_THUNK) {
                patchable.get(name)
            } else if x64 {
                functions.get(name)
            } else {
                None
            };
            if let Some(&target) = target
                && seen.insert(name)
            {
                aliases.push((name, target));
            }
        }
    }
    aliases
}

fn defined(symbol: &bald_coff_types::Symbol) -> bool {
    symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0
}
