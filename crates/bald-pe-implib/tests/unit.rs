use bald_coff_archive::{IMPORT_NAME_NAME, IMPORT_NAME_NOPREFIX, IMPORT_NAME_UNDECORATE};
use bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
use bald_coff_types::IMAGE_FILE_MACHINE_I386;
use bald_pe_implib::{definition_file, import_library};
use bald_pe_implib_names::{lld_link_import_symbol, renames};
use bald_pe_write_types::ExportSymbol;
use bstr::BString;

fn symbol(name: &str) -> ExportSymbol {
    ExportSymbol {
        target: None,
        name: name.to_owned().into(),
        ordinal: 1,
        explicit_ordinal: false,
        is_data: false,
        noname: false,
        private: false,
        is_constant: false,
        renames: None,
    }
}

#[test]
fn gnu_definition_files_name_renamed_exports_internal_symbols() {
    let export = |name: &str, local: &str| ExportSymbol {
        target: Some(bald_pe_write_types::ExportTarget::Local(local.to_owned().into())),
        ..symbol(name)
    };
    let exports = [export("Add", "_Add@8"), export("Fmul", "@Fmul@8"), export("plain", "_plain")];
    assert_eq!(
        String::from_utf8(definition_file(None, &exports, Some(true))).unwrap(),
        "EXPORTS\n    Add = Add@8 @1\n    Fmul = @Fmul@8 @1\n    plain @1\n"
    );
    assert_eq!(String::from_utf8(definition_file(None, &exports[2..], None)).unwrap(), "EXPORTS\n  plain @1\n");
    let x64 = [export("alias1", "f2"), export("f1", "f1")];
    assert_eq!(
        String::from_utf8(definition_file(None, &x64, Some(false))).unwrap(),
        "EXPORTS\n    alias1 = f2 @1\n    f1 @1\n"
    );
}

#[test]
fn builds_archive_with_public_symbol_pair() {
    let archive = import_library(IMAGE_FILE_MACHINE_AMD64, b"example.dll", &[symbol("run")]).unwrap();
    assert!(archive.starts_with(b"!<arch>\n"));
    assert!(archive.windows(4).any(|bytes| bytes == b"run\0"));
    assert!(archive.windows(10).any(|bytes| bytes == b"__imp_run\0"));
}

#[test]
fn lld_link_members_import_the_listed_name() {
    let import = |name: &str, target: &str, unprefixed: bool| {
        let mut export = symbol(name);
        export.target = Some(bald_pe_write_types::ExportTarget::Local(target.to_owned().into()));
        if unprefixed {
            export.renames = Some(Box::new(bald_pe_write_types::ExportRenames { unprefixed, ..Default::default() }));
        }
        let (symbol, name_type) = lld_link_import_symbol(IMAGE_FILE_MACHINE_I386, &export, false);
        assert_eq!(renames::applied(name_type, &symbol), name, "{symbol}");
        (symbol, name_type)
    };
    // lld-link 23 offers `_baz`, `_b20@4` NOPREFIX and `__b22`.
    let undecorate = |symbol: &str| (BString::from(symbol), IMPORT_NAME_UNDECORATE);
    assert_eq!(import("baz", "_std@4", false), undecorate("_baz@4"));
    assert_eq!(import("baz", "@fast@8", false), undecorate("@baz@8"));
    assert_eq!(import("baz", "?cpp@@YAXXZ", false), undecorate("?baz@@YAXXZ"));
    let named = (BString::from("_b20@4"), IMPORT_NAME_NAME);
    assert_eq!(import("_b20@4", "_foo", false), named);
    let prefixed = (BString::from("__b22"), IMPORT_NAME_NOPREFIX);
    assert_eq!(import("_b22", "vec@@8", false), prefixed);
    // Where lld-link's binds, Bald's is the same.
    assert_eq!(import("d1", "_std@4", true), (BString::from("d1"), IMPORT_NAME_NAME));
    let cdecl = (BString::from("_b7"), IMPORT_NAME_NOPREFIX);
    assert_eq!(import("b7", "_foo", false), cdecl);
}

#[test]
fn rejects_unsupported_machine() {
    let error = import_library(0, b"example.dll", &[]).unwrap_err();
    assert!(error.to_string().contains("unsupported"));
}

#[test]
fn rejects_embedded_nul_names() {
    let error = import_library(IMAGE_FILE_MACHINE_AMD64, b"bad\0.dll", &[]).unwrap_err();
    assert!(error.to_string().contains("DLL name contains a NUL"));

    let error = import_library(IMAGE_FILE_MACHINE_AMD64, b"example.dll", &[symbol("bad\0name")]).unwrap_err();
    assert!(error.to_string().contains("contains a NUL byte"));
}
