use bald_macho_input::{MachoObject, archive::ArchiveSymbols};

/// Compare the lazy archive scan with the external names in symbol-table order.
pub fn check_archive_names(object: &MachoObject<'_>, summary: &ArchiveSymbols<'_>) {
    let mut defined = Vec::new();
    let mut undefined = Vec::new();
    for symbol in &object.symbols {
        if symbol.is_stab() || !symbol.is_ext() {
            continue;
        }
        if symbol.n_type_field() == bald_macho_types::N_INDR {
            defined.push(object.sym_name(symbol));
            undefined.push(object.indirect_target(symbol));
        } else if symbol.is_defined_sect() || symbol.is_common() || symbol.is_absolute() {
            defined.push(object.sym_name(symbol));
        } else if symbol.is_undef() {
            undefined.push(object.sym_name(symbol));
        }
    }
    assert!(summary.defined.iter().map(|name| name.bytes()).eq(defined));
    assert!(summary.undefined.iter().map(|name| name.bytes()).eq(undefined));
}
