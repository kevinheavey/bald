use bald_elf_abi::{Rela, Shdr};
use bald_elf_types::{SHF_ALLOC, SHT_PROGBITS, SHT_RELA, SHT_SYMTAB};
use bald_input_relocations::parse;
use bald_input_storage::LinkStorage;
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

/// With this many tables they are checked after the pass, and with this many rows in parallel.
#[test]
fn the_first_of_many_bad_tables_is_reported() {
    const TABLES: usize = 1100;
    const ROWS: usize = 64;
    let mut rows = vec![Rela { r_offset: 8, r_info: 0, r_addend: 0 }; TABLES * ROWS];
    rows[700 * ROWS + 5].r_offset = 70;
    rows[900 * ROWS + 1].r_offset = 90;
    let mut image = vec![0; 64];
    image[18] = 62;
    let mut sections: Vec<Shdr> = vec![bytemuck::Zeroable::zeroed(); 2 * TABLES + 2];
    let symtab = 2 * TABLES + 1;
    sections[symtab].sh_type = SHT_SYMTAB;
    for table in 0..TABLES {
        let target = &mut sections[1 + table];
        target.sh_type = SHT_PROGBITS;
        target.sh_flags = SHF_ALLOC;
        target.sh_size = 8;
        let header = &mut sections[1 + TABLES + table];
        header.sh_type = SHT_RELA;
        header.sh_link = symtab as u32;
        header.sh_info = 1 + table as u32;
        header.sh_entsize = 24;
        header.sh_offset = (64 + table * ROWS * 24) as u64;
        header.sh_size = (ROWS * 24) as u64;
    }
    for threads in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        for (repaired, offset) in [(false, "0x46"), (true, "0x5a")] {
            let mut rows = rows.clone();
            if repaired {
                rows[700 * ROWS + 5].r_offset = 8;
            }
            let bytes = [&image, bytemuck::cast_slice(&rows)].concat();
            let error = bald_test_support_par::install(&pool, |par| {
                let storage = LinkStorage::new();
                let parsed = parse(par, &storage, "many.o", &bytes, &sections, (1, Some(symtab)), TABLES);
                parsed.err().unwrap().to_string()
            });
            assert!(error.contains(offset), "{error}");
        }
    }
}
