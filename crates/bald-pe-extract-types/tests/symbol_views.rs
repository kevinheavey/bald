use bald_coff as coff;
use bald_llvm_lto_types::ModuleMetadata;
use bald_pe_driver_lto::lto::{summary, summary_for_linker};
use bald_pe_extract_types::names::ArchiveNames;
use bald_pe_extract_types::{ArchiveSymbols, SymbolCache, cached_archive_symbols};

fn coff_archive_symbols<'a>(o: &coff::CoffObject<'a>, names: &mut ArchiveNames<'a>) -> ArchiveSymbols {
    cached_archive_symbols(o, bald_pe_extract_types::direct_object_key(0), names, &mut SymbolCache::default(), false)
        .as_ref()
        .clone()
}

#[test]
fn symbol_views_preserve_resolution_kinds_and_directives() {
    let metadata = ModuleMetadata {
        adapter_symbols_ordered: false,
        triple: b"x86_64-pc-windows-msvc".to_vec(),
        linker_options: b" /DEFAULTLIB:runtime /INCLUDE:root".to_vec(),
        symbols: vec![
            (b"ordinary_definition".to_vec(), 0x1900),
            (b"common".to_vec(), 0x1a00),
            (b"undefined".to_vec(), 0x400),
            (b"weak_definition".to_vec(), 0x1b00),
            (b"weak_undefined".to_vec(), 0x500),
            (b"internal".to_vec(), 0x900),
        ],
    };
    let bytes = summary(0x8664, &metadata).unwrap();
    let lld_bytes = summary_for_linker::<true>(0x8664, &metadata).unwrap();
    let object = coff::CoffObject::parse("summary", &bytes).unwrap();
    let plan = bald_pe_symbol_plan::SymbolPlan::new(&object, false);
    for (name, &origin) in plan.names.iter().zip(&plan.symbols) {
        if name.as_ref() == b"root" {
            assert_eq!(origin, u32::MAX);
        } else if origin != u32::MAX {
            assert_eq!(object.symbol_name(&object.symbols[origin as usize]), name.as_ref());
        }
    }
    let mut names = ArchiveNames::default();
    let symbols = coff_archive_symbols(&object, &mut names);
    for name in [b"ordinary_definition".as_slice(), b"common", b"weak_definition"] {
        assert!(symbols.defined.contains(&names.lookup(name).unwrap()));
    }
    for name in [b"undefined".as_slice(), b"root"] {
        assert!(symbols.undefined.contains(&names.lookup(name).unwrap()));
    }
    assert!(names.lookup(b"weak_undefined").is_none(), "GNU weak IR references do not demand archive extraction");
    assert!(names.lookup(b"internal").is_none());
    assert_eq!(
        object.directive_values(bald_coff_directive_option::DirectiveOption::DefaultLib).next().unwrap(),
        b"runtime"
    );
    let object = coff::CoffObject::parse("lld-summary", &lld_bytes).unwrap();
    let symbols = coff_archive_symbols(&object, &mut names);
    assert!(
        symbols.undefined.contains(&names.lookup(b"weak_undefined").unwrap()),
        "LLD weak IR references pull archives"
    );
}

#[test]
fn directive_exports_wait_while_include_remains_ordinary_demand() {
    let metadata = ModuleMetadata {
        adapter_symbols_ordered: false,
        triple: b"x86_64-pc-windows-msvc".to_vec(),
        linker_options: b" /EXPORT:visible=late /INCLUDE:root".to_vec(),
        symbols: Vec::new(),
    };
    let bytes = summary(0x8664, &metadata).unwrap();
    let object = coff::CoffObject::parse("directives.obj", &bytes).unwrap();
    let mut names = ArchiveNames::default();
    let symbols = coff_archive_symbols(&object, &mut names);
    assert!(symbols.exports);
    assert_eq!(symbols.undefined, [names.lookup(b"root").unwrap()]);
    assert!(names.lookup(b"late").is_none(), "an export is not ordinary archive demand");
}
