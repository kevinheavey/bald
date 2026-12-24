//! Call the same indexed search as bald_elf_replace_moves::dependents.
use bald_elf_replace_elf::symbol_tables;
use bald_elf_replace_inputs_tables::{Member, Table, Tables};
use bald_par::Par;
use rustc_hash::FxHashSet;

fn main() {
    // Raw symbol names as byte lists, then object paths in input order.
    let mut args = std::env::args().skip(1);
    let names: FxHashSet<Vec<u8>> = args
        .by_ref()
        .take_while(|arg| arg != "--")
        .map(|name| name.split('.').map(|b| b.parse().unwrap()).collect())
        .collect();
    let files: Vec<_> = args.map(|path| std::fs::read(path).unwrap()).collect();
    assert!(!files.is_empty());
    let tables: Vec<_> = files
        .iter()
        .enumerate()
        .map(|(index, data)| {
            let (symtab, strtab, first_global) = symbol_tables(data).unwrap();
            Table {
                member: Member { data, name: None, archive: None, path: index.to_string(), recorded: Some(index.to_string()) },
                symtab,
                strtab,
                first_global,
            }
        })
        .collect();
    Par::enter(move |par| {
        let tables = Tables::new(tables, None);
        let users = tables.users(par, &names).expect("unreadable symbol table");
        assert_eq!(tables.users(par, &names).unwrap(), users);
        for (index, data) in users {
            assert_eq!(tables.tables()[index.parse::<usize>().unwrap()].member.data, data);
            println!("{index}");
        }
        let (parts, _) = tables.into_parts();
        assert!(Tables::new(parts, Some("missing".into())).users(par, &names).is_none());
    });
}
