//! ARM64EC import libraries' names, as llvm's `writeImportLibrary` and
//! `COFFImportFile` give them: a function's member is named for its ARM64EC
//! spelling and imports its plain name.
use bald_coff_archive::IMPORT_NAME_EXPORTAS;
use bstr::{BStr, BString};

/// A function import's member name, name type and export name, from the
/// ones another machine's would have.
pub fn function(
    name: &[u8],
    name_type: u16,
    export_name: Option<&BStr>,
    noname: bool,
) -> Result<(BString, u16, Option<BString>), String> {
    let named = !noname && export_name.is_none();
    let export_name = export_name.map(BString::from);
    match bald_pe_arm64ec_names::mangled(name) {
        Some(mangled) if named => Ok((mangled.into(), IMPORT_NAME_EXPORTAS, Some(name.into()))),
        Some(mangled) => Ok((mangled.into(), name_type, export_name)),
        None if named => match bald_pe_arm64ec_names::demangled(name) {
            Some(plain) => Ok((name.into(), IMPORT_NAME_EXPORTAS, Some(plain.into()))),
            None => Err(format!("invalid ARM64EC function name `{}`", String::from_utf8_lossy(name))),
        },
        None => Ok((name.into(), name_type, export_name)),
    }
}

/// The names a member named `name` of `import_type` defines, by its plain
/// name: its `__imp_` slot; a function's or constant's bare name; and a
/// function's auxiliary slot and ARM64EC thunk (`name` itself).
pub fn symbols(name: &[u8], import_type: u16) -> Vec<Vec<u8>> {
    let plain = bald_pe_arm64ec_names::demangled(name).unwrap_or_else(|| name.to_vec());
    let mut symbols = vec![[b"__imp_".as_slice(), &plain].concat()];
    if import_type != bald_coff_archive::IMPORT_TYPE_DATA {
        symbols.push(plain.clone());
    }
    if import_type == bald_coff_archive::IMPORT_TYPE_CODE {
        symbols.extend([[b"__imp_aux_".as_slice(), &plain].concat(), name.to_vec()]);
    }
    symbols
}
