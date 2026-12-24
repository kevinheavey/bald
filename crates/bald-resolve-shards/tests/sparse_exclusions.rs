use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::FileRef;
use bald_resolve_shards::{ResolveMid, ResolvePolicy, resolve_mid, resolve_phase1};
use bald_resolve_types::Definition;
use std::process::Command;

const POLICY: ResolvePolicy<'static> = ResolvePolicy {
    duplicate_warnings: None,
    error_limit: 20,
    relocatable: false,
    allow_multiple_def: false,
    lld_duplicates: false,
    demangle: false,
    def_sections: false,
};

fn resolve_keyed<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    policy: ResolvePolicy<'_>,
) -> ResolveMid<'link> {
    let phase = bald_test_support_par::par(|par| resolve_phase1(par, storage, files, &[], false, true)).unwrap();
    bald_test_support_par::par(|par| resolve_mid(par, storage, files, discarded, phase, policy))
}

fn object(source: &str) -> Vec<u8> {
    let root = tempfile::tempdir().unwrap();
    let input = root.path().join("input.s");
    let output = root.path().join("input.o");
    std::fs::write(&input, source).unwrap();
    let status = Command::new("clang")
        .args(["--target=x86_64-linux-gnu", "-c"])
        .arg(input)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert!(status.status.success(), "{}", String::from_utf8_lossy(&status.stderr));
    std::fs::read(output).unwrap()
}

#[test]
fn empty_file_shards_preserve_dense_symbol_targets() {
    let storage = LinkStorage::new();
    let names: Vec<_> = (0..24).map(|i| format!("sparse-{i}.o")).collect();
    let bytes: Vec<_> = (0..24).map(|i| object(&format!(".text\n.globl sparse_{i}\nsparse_{i}: ret\n"))).collect();
    let empty = object(".data\n.byte 1\n");
    let mut files: Vec<FileRef<'_>> = names
        .iter()
        .zip(&bytes)
        .map(|(name, data)| &*bald_test_support_par::par(|par| parse_object(par, &storage, name, data)).unwrap())
        .collect();
    files.insert(7, bald_test_support_par::par(|par| parse_object(par, &storage, "no-globals.o", &empty)).unwrap());
    let mid = resolve_keyed(&storage, &files, &vec![None; files.len()], POLICY);
    assert!(mid.errors.is_empty() && mid.shard_out.iter().all(|shard| shard.errors.is_empty()));
    for i in 0..24 {
        let name = format!("sparse_{i}");
        let Definition::Section(symbol) = mid.lookup_def(name.as_bytes()).unwrap() else {
            panic!("lost {name}");
        };
        assert_eq!(symbol.file.index(), i + usize::from(i >= 7));
        let file = files[symbol.file.index()];
        assert_eq!(file.sym_name(&file.symbols[symbol.sym.index()]), name.as_bytes());
    }
}

#[test]
fn excluded_definitions_keep_frontend_and_partial_policy() {
    let ordinary = object(".text\n.globl foo\nfoo: ret\n");
    let excluded = object(".section .excluded,\"axe\",@progbits\n.globl foo\nfoo: ret\n");
    for lld in [false, true] {
        for partial in [false, true] {
            for excluded_first in [false, true] {
                let storage = LinkStorage::new();
                let regular =
                    &*bald_test_support_par::par(|par| parse_object(par, &storage, "ordinary.o", &ordinary)).unwrap();
                let omitted =
                    &*bald_test_support_par::par(|par| parse_object(par, &storage, "excluded.o", &excluded)).unwrap();
                let files = if excluded_first { [omitted, regular] } else { [regular, omitted] };
                let mid = resolve_keyed(
                    &storage,
                    &files,
                    &[None, None],
                    ResolvePolicy { relocatable: partial, lld_duplicates: lld, ..POLICY },
                );
                assert_eq!(mid.shard_out.iter().any(|shard| !shard.errors.is_empty()), partial);
                if !partial {
                    let Definition::Section(symbol) = mid.lookup_def(b"foo").unwrap() else {
                        panic!("lost ordinary foo");
                    };
                    assert_eq!(files[symbol.file.index()].name, "ordinary.o");
                }
            }
        }
    }
}

#[test]
fn excluded_only_definition_retains_strong_discarded_demand() {
    let bytes = object(".data\n.quad foo\n.section .excluded,\"ae\",@progbits\n.globl foo\nfoo:.quad 7\n");
    for lld in [false, true] {
        let storage = LinkStorage::new();
        let files =
            [bald_test_support_par::par(|par| parse_object(par, &storage, "excluded.o", &bytes)).unwrap()
                as FileRef<'_>];
        let mid = resolve_keyed(&storage, &files, &[None], ResolvePolicy { lld_duplicates: lld, ..POLICY });
        let global = mid.globals.iter().find(|global| global.name() == b"foo").unwrap();
        assert!(global.lost_copy == bald_resolve_types::LostCopy::Strong);
        assert!(global.strong_reference().is_some());
        assert!(matches!(global.def, Definition::WeakUndef));
    }
}

#[test]
fn colliding_routes_keep_the_first_strong_definition_and_report_the_second() {
    use bald_resolve_types::{name_hash, shard_of_hash};
    let route = |name: &str| shard_of_hash(name_hash(name.as_bytes()));
    let sibling = (0..1024)
        .map(|i| format!("sibling_{i}"))
        .find(|s| route(s) == route("winner"))
        .expect("another symbol in the winner's shard");
    let objects = [
        object(&format!(".text\n.globl {sibling}\n{sibling}: ret\n.weak winner\nwinner: ret\n")),
        object(".text\n.globl winner\nwinner: ret\n"),
        object(".text\n.globl winner\nwinner: ret\n"),
    ];
    let storage = LinkStorage::new();
    let names = ["weak.o", "strong.o", "duplicate.o"];
    bald_test_support_par::par(|par| {
        let files: Vec<FileRef<'_>> =
            names.iter().zip(&objects).map(|(name, data)| &*parse_object(par, &storage, name, data).unwrap()).collect();
        let phase = resolve_phase1(par, &storage, &files, &[], false, false).unwrap();
        let mid = resolve_mid(par, &storage, &files, &[None, None, None], phase, POLICY);
        assert!(mid.errors.is_empty());
        assert_eq!(mid.shard_out.iter().map(|s| s.errors.len()).sum::<usize>(), 1);
        for (name, expected) in [("winner", 1), (sibling.as_str(), 0)] {
            let Definition::Section(symbol) = mid.lookup_def(name.as_bytes()).unwrap() else {
                panic!("missing definition for {name}");
            };
            assert_eq!(symbol.file.index(), expected);
        }
    });
}

#[test]
fn partitioned_archive_keys_and_file_slots_agree() {
    use bald_input_types::{GsymMeta, LazySym, LoadedFile, MemberSymbols, MemberUnit};
    use bald_resolve_lazy_table::build_lazy_table;
    use bald_resolve_name_keys::{publish_rows, publish_table};
    use bald_resolve_types::{name_confirm, name_hash, shard_of_hash};
    use std::fmt::Write;

    // Reach the production table partition threshold. Keep full, empty
    // and sparse words, including both edges of a word, in the same link.
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let names: Vec<_> = (0..1 << 14).map(|i| format!("archive_{i}")).collect();
    let symbols: Vec<_> = names.iter().map(|name| LazySym::StrongDef(name.as_bytes())).collect();
    let meta: Vec<_> = names
        .iter()
        .map(|name| GsymMeta {
            h: name_hash(name.as_bytes()),
            c: name_confirm(keys, name.as_bytes()),
            len: name.len() as u32,
            flags: 0,
        })
        .collect();
    let member = MemberUnit {
        grouped: false.into(),
        has_deplibs: false,
        name: "lib.a(member.o)",
        archive_name_len: 5,
        rank: 0,
        read_until: 0.into(),
        data: &[],
        symbols: MemberSymbols::checked(&symbols, &meta),
    };
    let table = bald_test_support_par::par(|par| {
        build_lazy_table(par, keys, &[LoadedFile::Lazy(&member)], &[(&meta, meta.len())])
    });
    let table = publish_table(&storage, table);
    let present = |key: usize| match (key - 1) / 64 % 4 {
        0 => true,
        1 => false,
        _ => matches!((key - 1) % 64, 0 | 2 | 63),
    };
    // Force several unkeyed names into one shard. Their order is
    // different in the two inputs and independent of the archive keys.
    let shard = shard_of_hash(name_hash(b"direct"));
    let direct: Vec<_> = (0..8192)
        .map(|i| format!("direct_{i}"))
        .filter(|name| shard_of_hash(name_hash(name.as_bytes())) == shard)
        .take(8)
        .collect();
    assert_eq!(direct.len(), 8);
    let mut defs = String::from(".data\n");
    let mut refs = String::from(".data\n");
    for name in direct.iter().rev() {
        writeln!(defs, ".globl {name}\n{name}: .quad 1").unwrap();
    }
    for name in &direct {
        writeln!(refs, ".quad {name}").unwrap();
    }
    let mut expected = Vec::new();
    for name in names.iter().rev() {
        let entry = table.entry_by_name(keys, name.as_bytes()).unwrap();
        if present(entry.key()) {
            writeln!(defs, ".globl {name}\n{name}: .quad 2").unwrap();
            if expected.len().is_multiple_of(16) {
                writeln!(refs, ".quad {name}").unwrap();
            }
            expected.push((shard_of_hash(name_hash(name.as_bytes())), entry.key(), name.as_bytes()));
        }
    }
    let data = [object(&defs), object(&refs)];
    let files: [FileRef<'_>; 2] = [0, 1].map(|i| {
        &*bald_test_support_par::par(|par| parse_object(par, &storage, ["defs.o", "refs.o"][i], &data[i])).unwrap()
    });
    // Reuse extraction handles in the larger input. The smaller one
    // probes the table and must reach exactly the same numbers.
    let rows = files[0].gsym_meta;
    let entries = rows.iter().map(|m| table.entry(m.h, m.c, m.len as usize)).collect();
    publish_rows(&storage, table.name_key_bound(), entries, &[(rows.as_ptr() as usize, 0, rows.len())]);
    let mid = resolve_keyed(&storage, &files, &[None, None], POLICY);
    let index = mid.keyed.as_ref().expect("expected partitioned numbering");
    assert!(mid.errors.is_empty() && mid.shard_out.iter().all(|s| s.errors.is_empty()));
    // All keys precede unkeyed names in the same shard. For the
    // latter, take first occurrence order from the assembled symbol table.
    for (i, sym) in files[0].symbols[files[0].first_global..].iter().enumerate() {
        let name = files[0].sym_name(sym);
        if name.starts_with(b"direct_") {
            expected.push((shard, table.name_key_bound() + i, name));
        }
    }
    expected.sort_unstable();
    assert_eq!(mid.globals.len(), expected.len());
    for (global, (_, _, name)) in mid.globals.iter().zip(expected) {
        assert_eq!(global.name(), name);
    }
    assert_eq!(index.global_of_key(0), None);
    assert_eq!(index.global_of_key(usize::MAX), None);
    for name in &names {
        let key = table.entry_by_name(keys, name.as_bytes()).unwrap().key();
        let id = index.global_of_key(key);
        assert_eq!(id.is_some(), present(key));
        if let Some(id) = id {
            assert_eq!(mid.globals[id as usize].name(), name.as_bytes());
        }
    }
    // The referring input is much smaller than the global table.
    // Its global IDs cannot be used as its own symbol numbers.
    assert!(mid.file_globals[1].iter().any(|id| id.index() >= files[1].symbols.len()));
    for (file, row) in files.iter().zip(&mid.file_globals) {
        assert_eq!(row.len(), file.gsym_meta.len());
        for (i, id) in row.iter().enumerate() {
            let name = file.sym_name(&file.symbols[file.first_global + i]);
            assert_eq!(mid.globals[id.index()].name(), name);
            assert!(std::ptr::eq(mid.lookup_global(name).unwrap(), &mid.globals[id.index()]));
            let Definition::Section(def) = mid.globals[id.index()].def else {
                panic!("missing section definition for {name:?}");
            };
            assert_eq!(def.file.index(), 0);
            assert_eq!(files[0].sym_name(&files[0].symbols[def.sym.index()]), name);
        }
    }
}

#[test]
fn unkeyed_shards_follow_file_then_symbol_order() {
    use bald_resolve_types::{NSHARDS, name_hash, shard_of_hash};
    use std::fmt::Write;

    // Interleave all shards. The last file repeats the first file's
    // names in reverse and contributes a second round of fresh names.
    let mut buckets = vec![Vec::new(); NSHARDS];
    for i in 0..10000 {
        let name = format!("scatter_{i}");
        let shard = shard_of_hash(name_hash(name.as_bytes()));
        buckets[shard].push(name);
        if buckets.iter().all(|b| b.len() >= 5) {
            break;
        }
    }
    assert!(buckets.iter().all(|b| b.len() >= 5));
    let mut defs = String::from(".data\n");
    let mut refs = String::from(".data\n");
    for i in 0..3 {
        for bucket in &buckets {
            let name = &bucket[i];
            writeln!(defs, ".globl {name}\n{name}: .byte 1").unwrap();
        }
    }
    for bucket in buckets.iter().rev() {
        for name in bucket[..3].iter().rev() {
            writeln!(refs, ".quad {name}").unwrap();
        }
        for name in &bucket[3..5] {
            writeln!(refs, ".globl {name}\n{name}: .byte 2").unwrap();
        }
    }

    let data = [object(&defs), object(".data\n.byte 0\n"), object(&refs)];
    let storage = LinkStorage::new();
    bald_test_support_par::par(|par| {
        let files: [FileRef<'_>; 3] =
            [0, 1, 2].map(|i| &*parse_object(par, &storage, ["defs.o", "empty.o", "refs.o"][i], &data[i]).unwrap());
        let phase = resolve_phase1(par, &storage, &files, &[], false, false).unwrap();
        let mid = resolve_mid(par, &storage, &files, &[None, None, None], phase, POLICY);
        assert!(mid.errors.is_empty() && mid.shard_out.iter().all(|s| s.errors.is_empty()));
        assert!(mid.keyed.is_none() && mid.file_globals[1].is_empty());

        // Read actual symbol order from the objects, independent of the
        // assembler's choice of symbol table order and of native metadata.
        let mut expected = Vec::new();
        for shard in 0..NSHARDS {
            for file in files {
                for sym in &file.symbols[file.first_global..] {
                    let name = file.sym_name(sym);
                    if shard_of_hash(name_hash(name)) == shard && !expected.contains(&name) {
                        expected.push(name);
                    }
                }
            }
        }
        assert_eq!(expected.len(), NSHARDS * 5);
        assert_eq!(mid.globals.iter().map(|g| g.name()).collect::<Vec<_>>(), expected);
        for (file, row) in files.iter().zip(&mid.file_globals) {
            assert_eq!(row.len(), file.symbols.len() - file.first_global);
            for (id, sym) in row.iter().zip(&file.symbols[file.first_global..]) {
                assert_eq!(expected[id.index()], file.sym_name(sym));
            }
        }
    });
}

#[test]
fn winners_use_selected_files_and_absolute_symbol_numbers() {
    // A caller followed by four candidates in physical archive order.
    // The resolver receives the live files in their extraction order.
    let storage = LinkStorage::new();
    let inputs = [
        ("caller.o", ".data\n.quad packet, packet@SIZE, token, token@SIZE\n"),
        ("dormant.o", ".data\n.globl packet\npacket: .byte 0\n.size packet, 71\n"),
        (
            "body.o",
            concat!(
                ".data\n.local pad_a, pad_b\npad_a: .byte 0\npad_b: .byte 0\n",
                ".globl other, packet\nother: .zero 17\n.size other, .-other\n",
                ".comm spare,9,8\npacket: .zero 37\n.size packet, .-packet\n",
            ),
        ),
        (
            "weak.o",
            concat!(
                ".data\n.weak packet\npacket: .byte 9\n.size packet, 1\n",
                ".weak other\nother: .byte 1\n.size other, 1\n.comm spare,13,4\n",
            ),
        ),
        (
            "absolute.o",
            concat!(
                ".file \"constants.s\"\n.globl token\n.set token, 0\n.size token, 23\n",
                ".globl idle\n.set idle, 0\n.size idle, 19\n",
            ),
        ),
    ];
    let bytes: Vec<_> = inputs.iter().map(|(_, source)| object(source)).collect();
    let all: Vec<FileRef<'_>> = inputs
        .iter()
        .zip(&bytes)
        .map(|((name, _), data)| &*bald_test_support_par::par(|par| parse_object(par, &storage, name, data)).unwrap())
        .collect();
    for (order, body, absolute) in [([0, 3, 4, 2], 3, 2), ([0, 4, 2, 3], 2, 1)] {
        let files = order.map(|i| all[i]);
        for lld_duplicates in [false, true] {
            let policy = ResolvePolicy { lld_duplicates, ..POLICY };
            let mid = resolve_keyed(&storage, &files, &[None, None, None, None], policy);
            assert!(mid.errors.is_empty() && mid.shard_out.iter().all(|s| s.errors.is_empty()));
            assert_eq!(mid.file_globals[0].len(), 2);
            // The eager walk also reads winners without a relocation.
            assert!(matches!(mid.lookup_def(b"spare"), Some(Definition::Common { size: 13, align: 8 })));
            for (name, owner, size, used) in [
                (b"packet".as_slice(), body, 37, true),
                (b"token".as_slice(), absolute, 23, true),
                (b"other".as_slice(), body, 17, false),
                (b"idle".as_slice(), absolute, 19, false),
            ] {
                let Definition::Section(id) = mid.lookup_def(name).unwrap() else {
                    panic!("missing definition for {name:?}");
                };
                assert_eq!(id.file.index(), owner);
                let file = files[owner];
                let sym = &file.symbols[id.sym.index()];
                assert_eq!(file.sym_name(sym), name);
                let observed_size = sym.st_size;
                assert_eq!(observed_size, size);
                assert!(id.sym.index() >= file.first_global && file.first_global >= 2);
                let slot = id.sym.index() - file.first_global;
                let global = mid.file_globals[owner][slot];
                assert_eq!(mid.file_globals[0].contains(&global), used);
                assert_eq!(mid.globals[global.index()].name(), name);
            }
        }
    }
}
