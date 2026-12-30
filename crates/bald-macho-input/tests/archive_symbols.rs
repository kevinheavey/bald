mod fixture;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_archive_scan::scan_archive_symbols;
use bald_macho_input::{SymbolName, parse_bytes};
use bald_macho_types::{LC_LINKER_OPTION, MH_OBJECT, N_ABS, N_EXT, N_UNDF, N_WEAK_REF, Nlist64};

fn object() -> Vec<u8> {
    let header = fixture::arm64_header(MH_OBJECT, 1, 24);
    let strings = b"\0_common\0_undefined\0_weak\0_local\0_absolute\0";
    let symbols = [
        Nlist64 { n_strx: 1, n_type: N_UNDF | N_EXT, n_sect: 0, n_desc: 0, n_value: 8 },
        Nlist64 { n_strx: 9, n_type: N_UNDF | N_EXT, n_sect: 0, n_desc: 0, n_value: 0 },
        Nlist64 { n_strx: 20, n_type: N_UNDF | N_EXT, n_sect: 0, n_desc: N_WEAK_REF, n_value: 0 },
        Nlist64 { n_strx: 26, n_type: N_UNDF, n_sect: 0, n_desc: 0, n_value: 0 },
        Nlist64 { n_strx: 33, n_type: N_ABS | N_EXT, n_sect: 0, n_desc: 0, n_value: 42 },
    ];
    let table = fixture::symtab(56, symbols.len() as u32, strings.len() as u32);
    let mut data = bytemuck::bytes_of(&header).to_vec();
    data.extend_from_slice(bytemuck::bytes_of(&table));
    data.extend_from_slice(bytemuck::cast_slice(&symbols));
    data.extend_from_slice(strings);
    data
}

#[test]
fn summary_matches_full_parser_and_borrows_names() {
    let data = object();
    let parsed = parse_bytes("test".into(), &data).unwrap();
    let summary = scan_archive_symbols("test", &data).unwrap().unwrap();
    let defined: Vec<_> = parsed
        .symbols
        .iter()
        .filter(|s| s.is_ext() && (s.is_defined_sect() || s.is_common() || s.is_absolute()))
        .map(|s| parsed.sym_name(s))
        .collect();
    let undefined: Vec<_> = parsed
        .symbols
        .iter()
        .filter(|s| s.is_ext() && s.is_undef() && !s.is_common())
        .map(|s| parsed.sym_name(s))
        .collect();
    let bytes = |names: &[SymbolName<'_>]| names.iter().map(|name| name.bytes().to_vec()).collect::<Vec<_>>();
    assert_eq!(bytes(&summary.defined), defined);
    assert_eq!(bytes(&summary.undefined), undefined);
    assert_eq!(bytes(&summary.defined), [b"_common".as_slice(), b"_absolute"]);
    assert_eq!(bytes(&summary.undefined), [b"_undefined".as_slice(), b"_weak".as_slice()]);
    assert!(data.as_ptr_range().contains(&summary.defined[0].bytes().as_ptr()));
}

#[test]
fn summary_checks_untrusted_counts_offsets_and_terminators() {
    for offset in [40, 44, 48, 52, 56] {
        let mut data = object();
        Le::put_at::<u32>(&mut data, offset, u32::MAX);
        assert!(scan_archive_symbols("bad", &data).is_err(), "offset {offset}");
    }
    let mut data = object();
    *data.last_mut().unwrap() = b'x';
    assert!(scan_archive_symbols("bad", &data).is_err());
}

#[test]
fn autolink_uses_the_full_parser() {
    let mut data = object();
    Le::put_at::<u32>(&mut data, 32, LC_LINKER_OPTION);
    assert!(scan_archive_symbols("options", &data).unwrap().is_none());
}
