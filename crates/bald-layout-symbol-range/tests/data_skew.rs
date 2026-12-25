use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_symbol_range::drops_data_skew;

/// `.eh_frame` stands twice in GNU ld's default script, so with RELRO an empty
/// data segment behind it starts a page. Zeros keep the layout's place.
#[test]
fn read_only_exception_tables_drop_the_skew() {
    let section =
        |name: &str, flags, kind| bald_test_support_output_section::section(name.as_bytes(), flags, kind, 4, 1, 0);
    let frames = || section(".eh_frame", SHF_ALLOC, SHT_PROGBITS);
    let zeros = || section(".bss", SHF_ALLOC | SHF_WRITE, SHT_NOBITS);
    let placed = [(".bss".to_string(), 0x500000)];
    assert!(drops_data_skew(&[frames()], &[]));
    assert!(!drops_data_skew(&[frames(), zeros()], &[]));
    assert!(drops_data_skew(&[frames(), zeros()], &placed));
    assert!(!drops_data_skew(&[section(".rodata", SHF_ALLOC, SHT_PROGBITS)], &[]));
    assert!(!drops_data_skew(&[section(".eh_frame", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS)], &[]));
}
