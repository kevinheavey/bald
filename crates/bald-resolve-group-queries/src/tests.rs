use super::*;
use bald_input_name::NameHashContext;
use bald_input_types::GsymMeta;
use bald_resolve_lazy_table::build_lazy_table;

struct Input<'link> {
    name: &'link str,
    symbols: &'link [LazySym<'link>],
    metadata: &'link [GsymMeta],
    rank: u32,
}
impl<'link> ExtractionInput<'link> for Input<'link> {
    fn extraction_view(&self) -> ExtractionView<'_, 'link> {
        ExtractionView::Summary {
            name: self.name,
            data: &[],
            syms: bald_input_types::LazyRows::Ready(self.symbols),
            meta: self.metadata,
            lazy: true,
        }
    }
    fn archive_name_len(&self) -> u32 {
        self.name.find('(').unwrap() as u32
    }
    fn rank(&self) -> u32 {
        self.rank
    }
}

#[test]
fn closure_covers_backward_duplicate_and_wrapped_providers_and_whole_archives() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let symbols = [
        vec![LazySym::StrongDef(b"helper"), LazySym::StrongUndef(b"backward")],
        vec![LazySym::StrongDef(b"extra"), LazySym::StrongUndef(b"member_need")],
        vec![LazySym::StrongDef(b"application"), LazySym::StrongUndef(b"irrelevant")],
        vec![
            LazySym::StrongDef(b"root"),
            LazySym::StrongUndef(b"helper"),
            LazySym::StrongUndef(b"wrap_me"),
            LazySym::Common(b"common_need"),
        ],
        vec![LazySym::StrongDef(b"backward"), LazySym::StrongDef(b"common_need"), LazySym::StrongUndef(b"helper")],
        vec![LazySym::StrongDef(b"helper"), LazySym::StrongUndef(b"other_need")],
        vec![LazySym::StrongDef(b"wrap_me"), LazySym::StrongUndef(b"raw_need")],
        vec![LazySym::StrongDef(b"__wrap_wrap_me"), LazySym::StrongUndef(b"wrap_need")],
    ];
    let metadata: Vec<Vec<_>> = symbols
        .iter()
        .map(|symbols| {
            symbols
                .iter()
                .map(|symbol| {
                    let name = match symbol {
                        LazySym::StrongDef(name) | LazySym::StrongUndef(name) | LazySym::Common(name) => name,
                        LazySym::WeakUndef(_) | LazySym::Def(_) => unreachable!(),
                    };
                    GsymMeta { len: name.len() as u32, flags: 0, h: name_bytes_hash(name), c: name_confirm(keys, name) }
                })
                .collect()
        })
        .collect();
    let names = ["old(a)", "old(b)", "app(a)", "one(a)", "two(a)", "alt(a)", "raw(a)", "wrp(a)"];
    let ranks = [2, 2, 4, 6, 6, 8, 10, 12];
    let mut files: Vec<_> = (0..symbols.len())
        .map(|i| Input { name: names[i], symbols: &symbols[i], metadata: &metadata[i], rank: ranks[i] })
        .collect();
    let lazy_metadata: Vec<_> = metadata
        .iter()
        .zip(&symbols)
        .map(|(meta, symbols)| {
            (meta.as_slice(), symbols.iter().filter(|symbol| !matches!(symbol, LazySym::StrongUndef(_))).count())
        })
        .collect();
    let lazy = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &lazy_metadata));
    let rename = |name: &[u8]| (name == b"wrap_me").then_some(b"__wrap_wrap_me".as_slice());
    let queries = bald_test_support_par::par(|par| collect(par, &files, &lazy, keys, &rename).number());
    let full: FxHashSet<_> =
        bald_test_support_par::par(|par| collect_with::<_, _, false>(par, &files, &lazy, keys, &rename))
            .names()
            .collect();
    assert_eq!(full, queries.names().collect());
    for name in [
        b"helper".as_slice(),
        b"backward",
        b"member_need",
        b"other_need",
        b"wrap_me",
        b"__wrap_wrap_me",
        b"common_need",
        b"raw_need",
        b"wrap_need",
    ] {
        assert!(queries.find(name_confirm(keys, name), name).is_some(), "missing {}", String::from_utf8_lossy(name));
    }
    for name in [b"application".as_slice(), b"irrelevant", b"root", b"extra"] {
        assert!(!queries.find(name_confirm(keys, name), name).is_some());
    }
    // Summaries without cached metadata retain the same closure.
    let cached: FxHashSet<_> = queries.names().collect();
    for file in &mut files {
        file.metadata = &[];
    }
    let fallback: FxHashSet<_> =
        bald_test_support_par::par(|par| collect(par, &files, &lazy, keys, &rename).number()).names().collect();
    assert_eq!(cached, fallback);
    // Equal ranks confined to one archive do not make a group. Without
    // any repeated rank across archives no group pass can grow.
    for (index, file) in files.iter_mut().enumerate().skip(2) {
        file.rank = 2 * index as u32 + 2;
    }
    let ungrouped = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &lazy_metadata));
    assert!(bald_test_support_par::par(|par| collect(par, &files, &ungrouped, keys, &rename)).is_empty());
}

#[test]
fn large_parallel_frontier_matches_depth_first_closure() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let names: Vec<_> = (0..5000).map(|i| format!("name_{i}")).collect();
    let archive_names: Vec<_> = (0..5000).map(|i| format!("lib{i}(a)")).collect();
    let mut symbols: Vec<Vec<_>> =
        names.iter().map(|name| vec![LazySym::StrongDef(name.as_bytes()), LazySym::StrongUndef(b"terminal")]).collect();
    symbols.push(names.iter().map(|name| LazySym::StrongUndef(name.as_bytes())).collect());
    symbols.push(vec![]);
    let metadata: Vec<Vec<_>> = symbols
        .iter()
        .map(|syms| {
            syms.iter()
                .map(|sym| {
                    let name = match sym {
                        LazySym::StrongDef(n) | LazySym::StrongUndef(n) => n,
                        LazySym::WeakUndef(_) | LazySym::Def(_) | LazySym::Common(_) => {
                            unreachable!()
                        }
                    };
                    GsymMeta { c: name_confirm(keys, name), h: name_bytes_hash(name), len: name.len() as u32, flags: 0 }
                })
                .collect()
        })
        .collect();
    let files: Vec<_> = symbols
        .iter()
        .enumerate()
        .map(|(i, syms)| Input {
            name: if i < 5000 {
                &archive_names[i]
            } else if i == 5000 {
                "one(a)"
            } else {
                "two(a)"
            },
            symbols: syms,
            metadata: &metadata[i],
            rank: if i < 5000 { i as u32 * 2 + 4 } else { 2 },
        })
        .collect();
    let lazy_meta: Vec<_> = metadata.iter().enumerate().map(|(i, m)| (m.as_slice(), usize::from(i < 5000))).collect();
    let lazy = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &lazy_meta));
    let original: FxHashSet<_> =
        bald_test_support_par::par(|par| collect_with::<_, _, false>(par, &files, &lazy, keys, &|_| None))
            .names()
            .collect();
    assert_eq!(original.len(), 5001);
    for workers in [1, 4] {
        bald_test_support_par::install(&rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap(), |_| {
            let result: FxHashSet<_> =
                bald_test_support_par::par(|par| collect(par, &files, &lazy, keys, &|_| None)).names().collect();
            assert_eq!(original, result);
        });
    }
}

#[test]
fn renamed_tracking_names_do_not_skip_chained_wrap_provider_discovery() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let symbols = [
        vec![LazySym::StrongUndef(b"foo"), LazySym::StrongUndef(b"__wrap_foo")],
        vec![],
        vec![LazySym::StrongDef(b"__wrap___wrap_foo"), LazySym::StrongUndef(b"deep_need")],
    ];
    let metadata: Vec<Vec<_>> = symbols
        .iter()
        .map(|symbols| {
            symbols
                .iter()
                .map(|symbol| {
                    let name = match symbol {
                        LazySym::StrongDef(name) | LazySym::StrongUndef(name) => *name,
                        LazySym::WeakUndef(_) | LazySym::Def(_) | LazySym::Common(_) => {
                            unreachable!()
                        }
                    };
                    GsymMeta { len: name.len() as u32, flags: 0, h: name_bytes_hash(name), c: name_confirm(keys, name) }
                })
                .collect()
        })
        .collect();
    let files: Vec<_> = ["one(root)", "two(other)", "three(provider)"]
        .iter()
        .enumerate()
        .map(|(index, &name)| Input {
            name,
            symbols: &symbols[index],
            metadata: &metadata[index],
            rank: if index < 2 { 2 } else { 4 },
        })
        .collect();
    let lazy = bald_test_support_par::par(|par| {
        build_lazy_table(par, keys, &files, &[(&metadata[0], 0), (&[], 0), (&metadata[2], 1)])
    });
    let rename = |name: &[u8]| match name {
        b"foo" => Some(b"__wrap_foo".as_slice()),
        b"__wrap_foo" => Some(b"__wrap___wrap_foo".as_slice()),
        _ => None,
    };
    for queries in [
        bald_test_support_par::par(|par| collect(par, &files, &lazy, keys, &rename).number()),
        bald_test_support_par::par(|par| collect_with::<_, _, false>(par, &files, &lazy, keys, &rename).number()),
    ] {
        for name in [b"__wrap_foo".as_slice(), b"__wrap___wrap_foo", b"deep_need"] {
            assert!(
                queries.find(name_confirm(keys, name), name).is_some(),
                "missing {}",
                String::from_utf8_lossy(name)
            );
        }
    }
}

#[test]
fn first_occurrences_keep_their_own_lookup_hashes_across_empty_files() {
    // All file positions use the same table and even the same confirming
    // hash. The lookup hash distinguishes the first row from later copies.
    let a: Named<'_> = (b"a", 7, 11);
    let b: Named<'_> = (b"b", 7, 22);
    let c: Named<'_> = (b"c", 7, 33);
    let mut batch = vec![vec![]; 131];
    batch[1] = vec![b, a, (b"b", 7, 44)];
    batch[65] = vec![(b"a", 7, 55), c];
    batch[130] = vec![(b"c", 7, 66), b];
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let mut names = QueryNames::new();
            assert!(names.enter_all(par, &[]).next().is_none());
            assert_eq!(names.enter_all(par, &batch).collect::<Vec<_>>(), [b, a, c]);
            assert!(names.enter_all(par, &batch).next().is_none());
            let names = names.number();
            for (at, (name, confirm, _)) in [b, a, c].into_iter().enumerate() {
                assert_eq!(names.find(confirm, name), Some(at));
            }
        });
    }
}

#[test]
fn entering_batches_in_parallel_finds_the_names_one_by_one_would() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let spelled: Vec<String> = (0..5000).map(|i| format!("n{}", i * 7919 % 3001)).collect();
    let named: Vec<Vec<_>> = spelled
        .chunks(13)
        .map(|names| names.iter().map(|name| hashed(keys, name.as_bytes(), None)).collect())
        .collect();
    for workers in [1, 4] {
        bald_test_support_par::install(&rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap(), |par| {
            let (mut together, mut single) = (QueryNames::new(), QueryNames::new());
            for batch in named.chunks(100) {
                let expected: Vec<_> =
                    batch.iter().flatten().filter(|name| single.insert(name.0, name.1)).copied().collect();
                assert_eq!(together.enter_all(par, batch).collect::<Vec<_>>(), expected);
            }
            let together = together.number();
            assert_eq!(together.len(), 3001);
            let numbers: FxHashSet<_> =
                named.iter().flatten().map(|name| together.find(name.1, name.0).unwrap()).collect();
            assert_eq!(numbers, (0..3001).collect());
            assert_eq!(together.find(name_confirm(keys, b"absent"), b"absent"), None);
        });
    }
}

#[test]
fn one_shard_can_use_all_control_bytes() {
    // All these names start in the same bucket. Only the table's tag varies.
    let names: Vec<_> = (0..128).map(|i| format!("query{i}")).collect();
    let mut queries = QueryNames::new();
    let hash = |i: usize| (i as u64) << 57 | 0x1234_5678_9abc;
    for (i, name) in names.iter().enumerate() {
        assert_eq!(shard(hash(i)), shard(hash(0)));
        assert!(queries.insert(name.as_bytes(), hash(i)));
        assert!(!queries.insert(name.as_bytes(), hash(i)));
    }
    let numbered = queries.number();
    assert_eq!(numbered.len(), names.len());
    for (i, name) in names.iter().enumerate() {
        assert_eq!(numbered.find(hash(i), name.as_bytes()), Some(i));
        assert_eq!(numbered.find(hash(i), b"missing"), None);
    }
}
