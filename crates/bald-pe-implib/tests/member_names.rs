mod support;

use bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
use bald_pe_implib::import_library;
use bald_pe_write_types::ExportSymbol;

fn symbol(name: &str) -> ExportSymbol {
    support::export(name, None, 1)
}

#[test]
fn long_dll_names_go_through_the_long_name_table() {
    let mut data = symbol("value");
    data.is_data = true;
    let name = "averylonglibraryname1.dll";
    let archive = import_library(IMAGE_FILE_MACHINE_AMD64, name.as_bytes(), &[symbol("run"), data]).unwrap();
    let parsed = bald_test_support_par::par(|par| bald_coff_archive::Archive::parse(par, &archive)).unwrap();
    assert_eq!(parsed.members.len(), 7);
    let header = |at: usize| &archive[at..at + 16];
    let mut at = 8;
    let mut names = Vec::new();
    while at < archive.len() {
        names.push(String::from_utf8_lossy(header(at)).trim_end().to_owned());
        let size: usize = std::str::from_utf8(&archive[at + 48..at + 58]).unwrap().trim().parse().unwrap();
        at += 60 + size + (size & 1);
    }
    assert_eq!(names[..3], ["/", "/", "//"]);
    assert!(names[3..].iter().all(|name| name.starts_with('/')));
    let actual: Vec<_> = parsed.names.iter().skip(3).map(|name| name.as_bytes()).collect();
    assert!(actual.contains(&b"averylonglibraryname1_dll_d000000.o".as_slice()));
    assert!(actual.contains(&b"averylonglibraryname1_dll_d000003.o".as_slice()));
    // GNU ld orders `.idata$N` by member name, so the tail ending the
    // import tables, which defines `<dll>_iname`, must sort after the imports.
    let tail = parsed.index.iter().find(|(symbol, _)| *symbol == b"averylonglibraryname1_dll_iname").unwrap().1;
    let at = parsed.members.iter().position(|(offset, _)| *offset == tail).unwrap();
    let tail_name = &parsed.names[at + parsed.names.len() - parsed.members.len()];
    assert_eq!(tail_name.as_bytes(), actual.iter().copied().max().unwrap());
    assert!(archive.windows(name.len() + 1).any(|b| b == format!("{name}\0").as_bytes()));
    let index: Vec<&[u8]> = parsed.index.iter().map(|(symbol, _)| *symbol).collect();
    assert!(index.contains(&b"run".as_slice()));
    assert!(index.contains(&b"__imp_value".as_slice()));
    assert!(!index.contains(&b"value".as_slice()));
}
