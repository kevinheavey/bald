use bald_elf_abi::Rela;
use bald_reloc_records::Relocations;
use bald_reloc_records::bounds::Walked;

#[test]
fn skipped_edges_still_contribute_to_their_own_table_check() {
    let row = |r_offset, symbol: u64| Rela { r_offset, r_info: symbol << 32, r_addend: 0 };
    for (bad, diagnostic) in [(row(0, 1), "references symbol 1"), (row(9, 0), "outside its 8-byte section")] {
        let rows = [row(8, 0), bad];
        let table = Relocations::Full(&rows);
        let mut seen = 0;
        let walked = Walked::scan(&table, |_| seen += 1);
        assert_eq!(seen, 2);
        let valid = Relocations::Full(&rows[..1]);
        Walked::scan(&valid, |_| {}).check_deferred("test.o", 1, 8).unwrap();
        let err = walked.check_deferred("test.o", 1, 8).unwrap_err();
        assert!(err.to_string().contains(diagnostic), "{err}");
    }
}
