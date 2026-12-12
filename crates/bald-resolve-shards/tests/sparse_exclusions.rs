use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::FileRef;
use bald_resolve_shards::{ResolvePolicy, resolve_mid, resolve_phase1};
use bald_resolve_types::Definition;
use std::process::Command;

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
    let phase = bald_test_support_par::par(|par| resolve_phase1(par, &storage, &files, &[], false, true)).unwrap();
    let mid = bald_test_support_par::par(|par| {
        resolve_mid(
            par,
            &storage,
            &files,
            &vec![None; files.len()],
            phase,
            ResolvePolicy {
                duplicate_warnings: None,
                relocatable: false,
                allow_multiple_def: false,
                lld_duplicates: false,
                demangle: false,
                def_sections: false,
            },
        )
    });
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
                let phase =
                    bald_test_support_par::par(|par| resolve_phase1(par, &storage, &files, &[], false, true)).unwrap();
                let mid = bald_test_support_par::par(|par| {
                    resolve_mid(
                        par,
                        &storage,
                        &files,
                        &[None, None],
                        phase,
                        ResolvePolicy {
                            duplicate_warnings: None,
                            relocatable: partial,
                            allow_multiple_def: false,
                            lld_duplicates: lld,
                            demangle: false,
                            def_sections: false,
                        },
                    )
                });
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
        let phase = bald_test_support_par::par(|par| resolve_phase1(par, &storage, &files, &[], false, true)).unwrap();
        let mid = bald_test_support_par::par(|par| {
            resolve_mid(
                par,
                &storage,
                &files,
                &[None],
                phase,
                ResolvePolicy {
                    duplicate_warnings: None,
                    relocatable: false,
                    allow_multiple_def: false,
                    lld_duplicates: lld,
                    demangle: false,
                    def_sections: false,
                },
            )
        });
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
        let mid = resolve_mid(
            par,
            &storage,
            &files,
            &[None, None, None],
            phase,
            ResolvePolicy {
                duplicate_warnings: None,
                relocatable: false,
                allow_multiple_def: false,
                lld_duplicates: false,
                demangle: false,
                def_sections: false,
            },
        );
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
