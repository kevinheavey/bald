#![no_main]
use bald_input_types::LazySym;
use libfuzzer_sys::fuzz_target;
mod common;

const SHN_UNDEF: u32 = 0;
const SHN_COMMON: u32 = 0xfff2;
const STB_WEAK: u8 = 2;

fuzz_target!(|data: &[u8]| {
    let data = common::AlignedBytes::new(data);
    let data = data.as_slice();
    let storage = bald_input_storage::LinkStorage::new();
    let Ok(scan) =
        bald_test_support_par::par(|par| bald_input_scan::scan_member_retained(par, &storage, "fuzz.o", data))
    else {
        return;
    };
    if scan.is_lto || !scan.summary_known {
        return;
    }

    // Archive selection decides from the scan alone; the member is parsed
    // only once selected. Its summary must describe what the full parse sees:
    // one row per global symbol, in order, with the same name, and an
    // undefined or weak row exactly where the parsed symbol is one.
    let parsed = bald_input_storage::LinkStorage::new();
    let Ok(object) =
        bald_test_support_par::par(|par| bald_input_parse::parse_object(par, &parsed, "fuzz.o", data))
    else {
        return;
    };
    let rows = scan.symbols.rows();
    let globals = object.symbols.len() - object.first_global;
    assert_eq!(rows.len(), globals, "summary rows for {globals} global symbols");
    for (offset, row) in rows.iter().enumerate() {
        let index = object.first_global + offset;
        let symbol = &object.symbols[index];
        let name = object.sym_name(symbol);
        assert_eq!(row.name(), name, "global {index}");
        let shndx = object.sym_shndx(index);
        let weak = symbol.binding() == STB_WEAK;
        match row {
            LazySym::StrongUndef(_) | LazySym::WeakUndef(_) => {
                assert_eq!(shndx, SHN_UNDEF, "global {index} {name:?}: scanned as undefined");
                assert_eq!(matches!(row, LazySym::WeakUndef(_)), weak, "global {index} {name:?}: weak undefined");
            }
            LazySym::Common(_) => {
                assert_eq!(shndx, SHN_COMMON, "global {index} {name:?}: scanned as common");
            }
            LazySym::Def(_) | LazySym::StrongDef(_) => {
                assert!(shndx != SHN_UNDEF && shndx != SHN_COMMON, "global {index} {name:?}: scanned as defined");
                assert_eq!(matches!(row, LazySym::Def(_)), weak, "global {index} {name:?}: weak definition");
            }
        }
    }
});
