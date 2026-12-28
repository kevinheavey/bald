//! Exercise the production slot passes without constructing an output image.
use bald_elf_types::STT_GNU_IFUNC;
use bald_got_key::GotTarget;
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId, SymbolId};
use bald_iplt_table::IpltTable;
use bald_layout_ifunc_aliases::{canonicalize, exported::mark_words, lld, origins::Origins, sorted_places};
use bald_layout_import_flags::order::{Ranks, iplt};
use bald_reloc_scan::GF_IFUNC;
use bald_resolve_types::{Definition, Global, Resolution, ScriptSection, ScriptSymbol};
use bald_test_support_resolution::empty_resolution;

fn symbol(files: &[FileRef], file: u32, name: &[u8]) -> InputSymbolId {
    let obj = files[file as usize];
    let i = obj.symbols.iter().position(|sym| obj.sym_name(sym) == name).unwrap();
    assert_eq!(obj.symbols[i].sym_type(), STT_GNU_IFUNC);
    InputSymbolId::new(FileId::from_u32(file), SymbolId::from_usize_unchecked(i))
}

fn id(i: usize) -> GlobalId {
    GlobalId::from_usize_unchecked(i)
}

// Each expected slot gives its first ranked key. Include non-key aliases in the lookup check.
fn check(table: &IpltTable, names: &[GotTarget], keys: &[usize], slots: &[usize]) {
    assert!(table.keys.iter().copied().eq(keys.iter().map(|&i| names[i])));
    assert_eq!(table.slots.len(), names.len());
    for (name, index) in names.iter().zip(slots) {
        assert_eq!(table.slots[name].index(), *index);
    }
    assert_eq!(names.len(), slots.len());
}

fn direct(files: &[FileRef], res: &Resolution, names: &[GotTarget]) {
    for lld in [false, true] {
        // Synthetic conflicting seeds test replacement. GNU takes the last
        // insertion into the definition map (set traversal, not slot order).
        // LLD only indexes the owner. Neither pass compacts keys here.
        for order in [[0, 5], [5, 0]] {
            let mut table = IpltTable::default();
            for i in order {
                assert!(table.try_add(names[i]));
                table.canonical.insert(names[i]);
            }
            let winner = if lld { names[0] } else { *table.canonical.iter().last().unwrap() };
            let slot = table.slots[&winner];
            let mut flags = [u8::MAX; 10];
            canonicalize(files, res, &mut table, &mut flags, lld);
            assert!(table.keys == order.map(|i| names[i]));
            assert!(table.canonical == [0, 5, 6, 7].map(|i| names[i]).into_iter().collect());
            assert_eq!(table.slots.len(), 4);
            for i in [0, 5, 6, 7] {
                assert_eq!(table.slots[&names[i]], slot);
                assert_eq!(flags[i], !GF_IFUNC);
            }
        }

        // A script child that already has an address keeps it. Its own
        // children must follow that address regardless of hash iteration.
        let mut table = IpltTable::default();
        for seed in [0, 6] {
            assert!(table.try_add(names[seed]));
            table.canonical.insert(names[seed]);
        }
        let mut flags = [u8::MAX; 10];
        canonicalize(files, res, &mut table, &mut flags, lld);
        assert!(table.keys == [names[0], names[6]]);
        assert!(table.canonical == [0, 5, 6, 7].map(|i| names[i]).into_iter().collect());
        assert_eq!(table.slots.len(), 4);
        assert_eq!(flags[6], u8::MAX);
        for (i, slot) in [(0, 0), (5, 0), (6, 1), (7, 1)] {
            assert_eq!(table.slots[&names[i]].index(), slot);
        }

        // Owner, copied definition, and script chain. A copied definition by
        // itself does not supply a canonical slot for its owner in LLD mode.
        for seed in [0, 1, 5] {
            let mut table = IpltTable::default();
            assert!(table.try_add(names[seed]));
            let mut flags = [u8::MAX; 10];
            canonicalize(files, res, &mut table, &mut flags, lld);
            assert!(table.canonical.is_empty() && flags == [u8::MAX; 10]);
            table.canonical.insert(names[seed]);
            canonicalize(files, res, &mut table, &mut flags, lld);
            let expected: &[usize] = match seed {
                1 => &[1],
                5 if lld => &[5, 6, 7],
                _ => &[0, 5, 6, 7],
            };
            assert!(table.keys == [names[seed]]);
            assert!(table.canonical == expected.iter().map(|&i| names[i]).collect());
            assert_eq!(table.slots.len(), expected.len());
            for &i in expected {
                assert_eq!(table.slots[&names[i]].index(), 0);
            }
            for (i, flag) in flags.into_iter().enumerate() {
                assert_eq!(flag, if expected.contains(&i) { !GF_IFUNC } else { u8::MAX });
            }
        }
    }
}

fn run(files: &[FileRef], res: &Resolution) {
    let origins = Origins::new(res, true);
    let local = symbol(files, 0, b"priv");
    let mut names: Vec<_> = (0..10).map(|i| GotTarget::global(id(i))).collect();
    names.push(GotTarget::local(local.file, local.sym));
    direct(files, res, &names);

    for (lld_mode, reverse) in [(false, false), (true, false), (true, true)] {
        let mut table = IpltTable::default();
        let mut places = Default::default();
        assert!(origins.add(&mut table, &mut places, files, &names, lld_mode));
        assert!(origins.add(&mut table, &mut places, files, &names, lld_mode));
        let before = (table.keys.clone(), table.slots.clone());
        mark_words(files, &origins, &[], &mut table);
        assert!(table.resolver_words.is_empty());
        for export in [symbol(files, 0, b"native"), local] {
            table.resolver_words.clear();
            mark_words(files, &origins, &[export, export], &mut table);
            assert!(table.resolver_words == [0, 1, 5, 6, 7, 10].map(|i| names[i]).into_iter().collect());
        }
        mark_words(files, &origins, &[symbol(files, 1, b"remote")], &mut table);
        assert!(table.resolver_words == [0, 1, 4, 5, 6, 7, 10].map(|i| names[i]).into_iter().collect());
        assert!((table.keys.clone(), table.slots.clone()) == before);

        if lld_mode {
            assert_eq!(table.keys.len(), 11);
            let mut ranks: Vec<_> = (0..10).collect();
            if reverse {
                ranks.reverse();
            }
            iplt(&mut table, &Ranks::Full(&ranks));
            // Enter the private unify_origins through both production callers.
            lld::unify(res, &origins, &mut table);
            if reverse {
                check(&table, &names, &[9, 8, 7, 4, 3, 2, 1, 10], &[2, 6, 5, 4, 3, 2, 2, 2, 1, 0, 7]);
            } else {
                check(&table, &names, &[0, 1, 2, 3, 4, 8, 9, 10], &[0, 1, 2, 3, 4, 0, 0, 0, 5, 6, 7]);
            }
            assert!(!lld::share_places(files, &origins, &mut table, &[]));
            let direct = [names[1]].into_iter().collect();
            let marked = sorted_places(&table, (files, &origins), &direct);
            assert!(lld::share_places(files, &origins, &mut table, &marked));
            let updated = sorted_places(&table, (files, &origins), &direct);
            assert!(!lld::share_places(files, &origins, &mut table, &updated));
        }
        if lld_mode && reverse {
            check(&table, &names, &[9, 8, 7, 4, 3, 2], &[2, 2, 5, 4, 3, 2, 2, 2, 1, 0, 2]);
        } else {
            check(&table, &names, &[0, 2, 3, 4, 8, 9], &[0, 0, 1, 2, 3, 0, 0, 0, 4, 5, 0]);
        }
    }
}

fn main() {
    bald_test_support_par::par(|par| {
        let bytes: Vec<_> = std::env::args_os().skip(1).map(|path| std::fs::read(path).unwrap()).collect();
        let storage = LinkStorage::new();
        let files: [FileRef; 2] = [
            parse_object(par, &storage, "a.o", &bytes[0]).unwrap(),
            parse_object(par, &storage, "b.o", &bytes[1]).unwrap(),
        ];
        let names: [&[u8]; 10] =
            [b"base", b"native", b"separate", b"later", b"remote", b"copy", b"a", b"b", b"x", b"y"];
        let mut rows = files.map(|obj| {
            obj.symbols[obj.first_global..]
                .iter()
                .map(|sym| id(names.iter().position(|&name| name == obj.sym_name(sym)).unwrap()))
                .collect::<Vec<_>>()
        });
        let mut res = empty_resolution(storage.name_hash().keys(), names.map(Global::undefined).into());
        res.file_globals = rows.iter_mut().map(Vec::as_mut_slice).collect();
        for i in 0..5 {
            res.globals[i].def = Definition::Section(symbol(&files, u32::from(i == 4), names[i]));
        }
        res.globals[5].def = res.globals[0].def;
        res.defsym_aliases.push(id(5));
        for i in [6, 7] {
            res.globals[i].def = Definition::LinkerDefined;
            res.script_symbols.push(ScriptSymbol {
                thumb: false,
                global: id(i),
                sym_type: STT_GNU_IFUNC,
                section: ScriptSection::Evaluated,
                alias: Some(id(i - 1)),
            });
        }
        run(&files, &res);

        // RelativeTo is also a base for canonicalize, while origin() follows
        // explicit aliases only. A non-IFUNC script child stops propagation.
        res.script_symbols[1].alias = None;
        res.script_symbols[1].section = ScriptSection::RelativeTo(id(6));
        res.script_symbols.push(ScriptSymbol {
            thumb: false,
            global: id(8),
            sym_type: bald_elf_types::STT_FUNC,
            section: ScriptSection::Evaluated,
            alias: Some(id(7)),
        });
        let globals: Vec<_> = (0..10).map(|i| GotTarget::global(id(i))).collect();
        direct(&files, &res, &globals);
    });
}
