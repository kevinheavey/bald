//! An ARM64EC image's function exports, as lld-link 23 takes them
//! (`SymbolTable::fixupExports`, `addGCRoot`): the export table lists a
//! function by its plain name, and an export of `f` the link defines only
//! as `#f` exports that.
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_export_request::ExportRequest;
use rustc_hash::FxHashSet;

/// Name each function export by its plain name, unless EXPORTAS names it,
/// and point it at `#f` where the objects define that and not `f`.
pub fn fix_up(objects: &[CoffObject<'_>], requests: &mut [ExportRequest]) {
    let function = |request: &ExportRequest| !request.data && !request.constant && !request.is_forwarder();
    let wanted: FxHashSet<Vec<u8>> = (requests.iter().filter(|request| function(request)))
        .flat_map(|request| {
            bald_pe_arm64ec_names::mangled(request.target_name()).map(|m| [m, request.target_name().to_vec()])
        })
        .flatten()
        .collect();
    let mut defined: FxHashSet<&[u8]> = FxHashSet::default();
    if !wanted.is_empty() {
        for object in objects {
            for symbol in object.symbols.iter().filter(|symbol| symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL) {
                let name = object.symbol_name(&symbol);
                if (symbol.section_number != 0 || symbol.value != 0) && wanted.contains(name) {
                    defined.insert(name);
                }
            }
        }
    }
    for request in requests.iter_mut().filter(|request| function(request)) {
        if !defined.contains(request.target_name().as_slice())
            && let Some(mangled) = bald_pe_arm64ec_names::mangled(request.target_name())
            && defined.contains(mangled.as_slice())
        {
            request.set_local_target(mangled.into());
        }
        if request.renames.as_ref().is_none_or(|renames| renames.export_as.is_none())
            && let Some(plain) = bald_pe_arm64ec_names::demangled(&request.name)
        {
            request.name = plain.into();
        }
    }
}

/// The (plain, ARM64EC) names of each function export of an ARM64EC
/// spelling: the plain name, which an object may reference, aliases it as an
/// anti-dependency would, where nothing defines it (lld-link's `addGCRoot`).
pub fn aliases<'a>(objects: &'a [CoffObject<'a>], requests: &[ExportRequest]) -> Vec<(&'a [u8], &'a [u8])> {
    let wanted: FxHashSet<(Vec<u8>, &[u8])> = (requests.iter())
        .filter(|request| !request.data && !request.constant && !request.is_forwarder())
        .filter_map(|request| {
            Some((bald_pe_arm64ec_names::demangled(request.target_name())?, request.target_name().as_slice()))
        })
        .collect();
    if wanted.is_empty() {
        return Vec::new();
    }
    let names: FxHashSet<&[u8]> = wanted.iter().flat_map(|(plain, mangled)| [plain.as_slice(), *mangled]).collect();
    let mut found: rustc_hash::FxHashMap<&[u8], &'a [u8]> = rustc_hash::FxHashMap::default();
    for object in objects {
        for symbol in object.symbols.iter() {
            let name = object.symbol_name(&symbol);
            if names.contains(name) {
                found.entry(name).or_insert(name);
            }
        }
    }
    let mut aliases: Vec<_> = (wanted.iter())
        .filter_map(|(plain, mangled)| Some((*found.get(plain.as_slice())?, *found.get(mangled)?)))
        .collect();
    aliases.sort_unstable();
    aliases
}

/// The `EXP+` name of a function export's thunk: its export name's ARM64EC
/// spelling (lld-link's `maybeCreateECExportThunk`).
pub fn thunk_name(name: &[u8]) -> Vec<u8> {
    let name = bald_pe_arm64ec_names::mangled(name).unwrap_or_else(|| name.to_vec());
    [b"EXP+".as_slice(), &name].concat()
}

/// The function exports' thunks' names, in the order the link meets them,
/// before it merges duplicate exports.
pub fn thunk_order(requests: &[ExportRequest]) -> Vec<bstr::BString> {
    (requests.iter())
        .filter(|request| !request.data && !request.constant && !request.is_forwarder())
        .map(|request| thunk_name(&request.name).into())
        .collect()
}
