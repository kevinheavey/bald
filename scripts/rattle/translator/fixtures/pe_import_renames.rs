//! The import writer queries borrowed names in the regular-member map.
//! Keep both the full archive bytes and the exact rejected-name diagnostic.
use bald_pe_implib::{GnuExtras, dll_import_library, gnu_import_library, lld_link_import_library};
use bald_pe_write_types::{ExportRenames, ExportSymbol};

fn symbol(name: &[u8], ordinal: u16, import: Option<&[u8]>, export: Option<&[u8]>) -> ExportSymbol {
    ExportSymbol {
        name: name.into(),
        ordinal,
        target: None,
        explicit_ordinal: ordinal % 2 == 0,
        is_data: ordinal % 3 == 0,
        noname: false,
        private: false,
        is_constant: false,
        renames: Some(Box::new(ExportRenames {
            import_name: import.map(Into::into),
            export_as: export.map(Into::into),
            ..ExportRenames::default()
        })),
    }
}

fn archives(label: &str, dll: &[u8], symbols: &[ExportSymbol]) {
    for machine in [0x14c, 0x8664, 0xaa64, 0xa641] {
        for (kind, result) in [
            ("gnu", gnu_import_library(machine, dll, symbols, GnuExtras::default())),
            (
                "compat",
                gnu_import_library(
                    machine,
                    dll,
                    symbols,
                    GnuExtras { compat: true, leading_underscore: true, objects: &[] },
                ),
            ),
            ("direct", dll_import_library(machine, dll, symbols)),
            ("msvc", lld_link_import_library(machine, dll, symbols, false)),
            ("mingw", lld_link_import_library(machine, dll, symbols, true)),
        ] {
            let unsupported = machine == 0xa641 && matches!(kind, "gnu" | "compat");
            assert_eq!(result.is_err(), label.starts_with("nul-") || unsupported);
            match result {
                Ok(bytes) => {
                    assert!(bytes.starts_with(b"!<arch>\n"));
                    println!("{label} {machine} {kind} ok {bytes:?}");
                }
                Err(error) => {
                    println!("{label} {machine} {kind} err {:?}", format!("{error:#}"));
                }
            }
        }
    }
}

fn main() {
    let dll = b"module.dll";
    let mut exports = vec![
        symbol(b"api\xff", 1, None, None),
        symbol(b"alias", 2, Some(b"api\xff"), None),
        symbol(b"data", 3, Some(b"api\xff"), None),
        symbol(b"API@12", 4, Some(b"API"), None),
        symbol(b"api\xfe", 5, Some(b"missing\xff"), None),
        symbol(b"renamed", 6, None, Some(b"renamed\xff")),
        symbol(b"@fast@8", 7, None, Some(b"fast")),
    ];
    archives("aliases", dll, &exports);
    exports.reverse();
    archives("reversed", b"dir\\mod\xff.dll", &exports);
    let mut private = symbol(b"private\0x", 8, Some(b"a\0b"), None);
    private.private = true;
    exports.push(private);
    let mut by_number = symbol(b"ordinal", 9, Some(b"alt"), None);
    by_number.noname = true;
    exports.push(by_number);
    archives("private", dll, &exports);
    archives("nul-dll", b"dll\0name", &exports);

    let invalid = b"sym\xff\0tail";
    for (label, bad) in [
        ("nul-name", symbol(invalid, 1, None, None)),
        ("nul-import", symbol(b"valid", 2, Some(invalid), None)),
        ("nul-export", symbol(b"valid", 3, None, Some(invalid))),
    ] {
        let one = [bad];
        let gnu = gnu_import_library(0x8664, dll, &one, GnuExtras::default()).unwrap_err();
        assert_eq!(gnu.to_string(), "PE import symbol contains a NUL byte");
        let lld = lld_link_import_library(0x8664, dll, &one, false).unwrap_err();
        assert_eq!(lld.to_string(), r"PE import-library symbol `sym\xFF\0tail` contains a NUL byte");
        archives(label, dll, &one);
    }
}
