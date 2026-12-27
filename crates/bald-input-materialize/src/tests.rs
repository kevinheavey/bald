use super::*;
use bald_test_support_elf_images::lto_opts_object;

fn member<'a>(name: &'a str, data: &'a [u8], symbols: bald_input_types::MemberSymbols<'a>) -> MemberUnit<'a> {
    MemberUnit {
        grouped: Default::default(),
        has_deplibs: false,
        name,
        archive_name_len: 5,
        rank: 7,
        read_until: 7.into(),
        data,
        symbols,
    }
}

#[test]
fn one_and_two_workers_preserve_selected_order_prehashes_and_pipeline_origins() {
    for workers in [1, 2] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |_| {
            for raw in [false, true] {
                for pipelined in [false, true] {
                    let storage = LinkStorage::new();
                    let bytes = lto_opts_object(false);
                    let scan =
                        bald_test_support_par::par(|par| scan_elf_member(par, &storage, "lib.a(live.o)", &bytes))
                            .unwrap();
                    let live = member("lib.a(live.o)", &bytes, scan.symbols);
                    let dead =
                        member("lib.a(dead.o)", b"invalid unselected object", bald_input_types::MemberSymbols::EMPTY);
                    let eager =
                        bald_test_support_par::par(|par| parse_object(par, &storage, "eager.o", &bytes)).unwrap();
                    let pre = PreParsed::new(3);
                    let prepared = if pipelined {
                        pre.remember_globals(2, scan.symbols.metadata());
                        Some(
                            bald_test_support_par::par(|par| pre.fill(par, &storage, 2, live.name, live.data, (5, 7)))
                                .unwrap(),
                        )
                    } else {
                        None
                    };
                    let result = if raw {
                        bald_test_support_par::par(|par| {
                            materialize_selected_raw(
                                par,
                                &storage,
                                vec![RawInput::Object(eager), RawInput::Member(&dead), RawInput::Member(&live)],
                                &[true, false, true],
                                pipelined.then_some(&pre),
                            )
                        })
                    } else {
                        bald_test_support_par::par(|par| {
                            materialize_pre_indexed(
                                par,
                                &storage,
                                vec![LoadedFile::Eager(eager), LoadedFile::Lazy(&dead), LoadedFile::Lazy(&live)],
                                &[true, false, true],
                                pipelined.then_some(&pre),
                            )
                        })
                    }
                    .unwrap();
                    assert_eq!(result.file_indices, [0, 2]);
                    assert!(result.dsos.is_empty() && result.dso_indices.is_empty());
                    assert!(std::ptr::eq(result.files[0], eager));
                    let parsed = result.files[1];
                    assert_eq!(parsed.name, "lib.a(live.o)");
                    assert_eq!(parsed.origin.rank(), 7);
                    assert_eq!(parsed.origin.archive_name_len(), 5);
                    assert_eq!(parsed.source().encoded_parts(), ("lib.a", Some("live.o")));
                    assert!(std::ptr::eq(parsed.gsym_meta, scan.symbols.metadata()));
                    if let Some(prepared) = prepared {
                        assert!(std::ptr::eq(parsed, prepared));
                    }
                }
            }
        });
    }
}

#[test]
fn malformed_members_report_first_selected_error_in_both_collection_modes() {
    for workers in [1, 2] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |_| {
            for raw in [false, true] {
                for pipelined in [false, true] {
                    let storage = LinkStorage::new();
                    let first =
                        member("lib.a(first.o)", b"first malformed ELF", bald_input_types::MemberSymbols::EMPTY);
                    let second =
                        member("lib.a(second.o)", b"second malformed ELF", bald_input_types::MemberSymbols::EMPTY);
                    let pre = PreParsed::new(2);
                    if pipelined {
                        assert!(
                            bald_test_support_par::par(|par| pre.fill(
                                par,
                                &storage,
                                0,
                                first.name,
                                first.data,
                                (5, 7)
                            ))
                            .is_none()
                        );
                        assert!(
                            bald_test_support_par::par(|par| pre.fill(
                                par,
                                &storage,
                                1,
                                second.name,
                                second.data,
                                (5, 7)
                            ))
                            .is_none()
                        );
                    }
                    let result = if raw {
                        bald_test_support_par::par(|par| {
                            materialize_selected_raw(
                                par,
                                &storage,
                                vec![RawInput::Member(&first), RawInput::Member(&second)],
                                &[true, true],
                                pipelined.then_some(&pre),
                            )
                        })
                    } else {
                        bald_test_support_par::par(|par| {
                            materialize_pre_indexed(
                                par,
                                &storage,
                                vec![LoadedFile::Lazy(&first), LoadedFile::Lazy(&second)],
                                &[true, true],
                                pipelined.then_some(&pre),
                            )
                        })
                    };
                    let error = result.err().expect("invalid selected member must fail");
                    let display = format!("{error:#}");
                    assert!(display.contains(first.name), "{display}");
                    assert!(!display.contains(second.name), "{display}");
                }
            }
        });
    }
}

#[test]
fn direct_objects_keep_identity_origin_and_order() {
    let storage = LinkStorage::new();
    let bytes = lto_opts_object(false);
    bald_test_support_par::par(|par| {
        let a = parse_object(par, &storage, "lib.a(a.o)", &bytes).unwrap();
        a.origin = a.origin.with_archive_name_len(5).with_rank(7).try_with_load_order(11, true).unwrap();
        let b = parse_object(par, &storage, "b.o", &bytes).unwrap();
        for lld in [false, true] {
            let raw = vec![RawInput::Object(a), RawInput::Object(b), RawInput::Object(a)];
            let (loaded, indices) = materialize_partial(par, &storage, raw, lld, true).unwrap();
            assert!(indices.is_none());
            let [LoadedFile::Eager(first), LoadedFile::Eager(second), LoadedFile::Eager(last)] = loaded.as_slice()
            else {
                panic!("expected three eager files")
            };
            assert!(std::ptr::eq(*first, a) && std::ptr::eq(*second, b) && std::ptr::eq(*last, a));
            assert_eq!(first.origin.archive_name_len(), 5);
            assert_eq!(first.origin.rank(), 7);
            assert_eq!(first.origin.extraction_order(), 11);
        }
    });
}

#[test]
fn unclaimed_lto_preserves_indices_origin_and_lazy_bitcode_policy() {
    let storage = LinkStorage::new();
    let bytes = lto_opts_object(false);
    let fat = bald_input_types::LtoUnit {
        grouped: true.into(),
        name: "lib.a(fat.o)",
        archive_name_len: 5,
        archive_offset: None,
        rank: 9,
        read_until: 9,
        data: &bytes,
        syms: None,
        meta: &[],
        lazy: false,
        has_object_only: false,
    };
    let lazy = bald_input_types::LtoUnit {
        name: "lib.a(raw.bc)",
        data: b"BC\xc0\xde",
        lazy: true,
        grouped: true.into(),
        ..fat
    };
    bald_test_support_par::par(|par| {
        let obj = parse_object(par, &storage, "a.o", &bytes).unwrap();
        let raw = vec![RawInput::Lto(&fat), RawInput::Object(obj), RawInput::Lto(&lazy)];
        let (loaded, indices) = materialize_partial(par, &storage, raw, false, true).unwrap();
        assert_eq!(*indices.unwrap(), [0, 2]);
        let [LoadedFile::Eager(parsed), LoadedFile::Eager(direct), LoadedFile::Lazy(member)] = loaded.as_slice() else {
            panic!("expected fat object, direct object and lazy bitcode")
        };
        assert_eq!(parsed.origin.rank(), 9);
        assert_eq!(parsed.origin.archive_name_len(), 5);
        assert!(std::ptr::eq(*direct, obj));
        assert_eq!(member.name, lazy.name);
        assert_eq!(member.rank, 9);
        let error = materialize_one(par, &storage, RawInput::Lto(&lazy), true).err().unwrap();
        assert!(error.to_string().contains("lib.a(raw.bc): LLVM bitcode (LTO) archive member"));
    });
}
