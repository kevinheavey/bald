use bald_pe_write_types::ExportSymbol;

pub fn export(name: &str, symbol: Option<&str>, ordinal: u16) -> ExportSymbol {
    ExportSymbol {
        target: symbol.map(|symbol| bald_pe_write_types::ExportTarget::Local(symbol.to_owned().into())),
        name: name.to_owned().into(),
        ordinal,
        explicit_ordinal: false,
        is_data: false,
        noname: false,
        private: false,
        is_constant: false,
        renames: None,
    }
}
