use super::*;
use bald_wasm_binary::binary::{blob, name, section, uint};
use bald_wasm_inputs::inputs::{ArchivePool, EagerInputs};
use bald_wasm_resolution::winner::record_definition;

#[test]
fn parallel_definition_buckets_preserve_winners_and_conflict_fallback() {
    for (mode, symbols_per_object) in (0..7).flat_map(|mode| [17, 257, 2057, 8193].map(|size| (mode, size))) {
        let inputs: Vec<_> = (0..8)
            .map(|oi| {
                let mut bytes = b"\0asm\x01\0\0\0".to_vec();
                let ty = if mode == 5 && oi % 2 == 1 { &[1, 0x60, 1, 0x7f, 0][..] } else { &[1, 0x60, 0, 0][..] };
                section(&mut bytes, 1, ty);
                section(&mut bytes, 3, &[1, 0]);
                section(&mut bytes, 10, &[1, 2, 0, 0x0b]);
                let mut symbols = Vec::new();
                uint(&mut symbols, symbols_per_object);
                for si in 0..symbols_per_object {
                    let weak = mode == 1 || (mode == 2 && oi != 1) || mode == 5;
                    symbols.extend([0, u8::from(weak), 0]);
                    name(&mut symbols, &if mode == 0 { format!("symbol-{oi}-{si}") } else { format!("symbol-{si}") });
                }
                let mut linking = Vec::new();
                name(&mut linking, "linking");
                linking.push(2);
                section(&mut linking, 8, &symbols);
                section(&mut bytes, 0, &linking);
                bytes
            })
            .collect();
        let objects: Vec<_> = inputs
            .iter()
            .enumerate()
            .map(|(oi, bytes)| crate::parse::parse(format!("{oi}.o"), bytes).unwrap())
            .collect();
        let active = [true; 8];
        let opts = Options { allow_multiple_definition: mode == 3, ..Options::default() };
        let mut lto = crate::lto::Lto::new();
        if mode == 6 {
            lto.generated.push(1);
            lto.winning_bitcode.extend((0..symbols_per_object).map(|si| format!("symbol-{si}")));
        }
        let serial = select_definitions(&objects, &active, &opts, &mut vec![], &lto, Pass::Ordinary(()))
            .unwrap()
            .continue_value();
        if mode == 4 && symbols_per_object == 17 {
            assert!(serial.is_none());
            let variants = BTreeMap::new();
            let pass = Pass::<std::convert::Infallible>::Resolved(&variants);
            assert!(select_definitions(&objects, &active, &opts, &mut vec![], &lto, pass).is_err());
        }
        let expected = serial.as_ref().map(|defs| defs.iter().map(|(&k, &v)| (k, v)).collect::<BTreeMap<_, _>>());
        let mut names = crate::names::Names::default();
        // Provider IDs need not follow selected definition order.
        for object in objects.iter().rev() {
            for symbol in &object.symbols {
                names.intern_input(symbol.name);
            }
        }
        let mut slots = Vec::new();
        let complete = objects.iter().enumerate().all(|(oi, object)| {
            object.symbols.iter().enumerate().all(|(si, symbol)| {
                record_definition(&mut slots, names.find(symbol.name).unwrap(), &objects, rules(&opts, &lto), (oi, si))
                    .is_some()
            })
        });
        assert_eq!(complete, expected.is_some(), "retained fallback, mode {mode}");
        if complete {
            let defs = Definitions::Interned { names, slots };
            assert_eq!(defs.iter().map(|(&k, &v)| (k, v)).collect::<BTreeMap<_, _>>(), expected.clone().unwrap(),);
        }
        let rules = rules(&opts, &lto);
        for threads in [1, 2, 8] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            let parallel = bald_test_support_par::par(|par| parallel_definitions(par, &objects, &active, rules, &pool));
            assert_eq!(
                parallel.as_ref().map(|defs| defs.iter().map(|(&k, &v)| (k, v)).collect::<BTreeMap<_, _>>()),
                expected,
                "mode {mode}, threads {threads}"
            );
            if let Some(defs) = parallel {
                let mut copied = defs.clone();
                assert_eq!(copied.insert("new-alias", (7, 0)), None);
                assert_eq!(copied.insert("new-alias", (6, 0)), Some((7, 0)));
                *copied.entry("new-alias").or_insert((5, 0)) = (4, 0);
                assert_eq!(copied["new-alias"], (4, 0));
                assert!(!defs.contains_key("new-alias"));
                for (&key, &value) in defs.iter() {
                    assert_eq!(defs.get(key), Some(&value));
                }
            }
        }
    }
}

#[test]
fn definitions_keep_input_and_generated_names_after_object_changes() {
    let storage = bald_input_storage::LinkStorage::new();
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    let mut symbols = vec![2];
    for label in ["borrowed", "renamed"] {
        symbols.push(1);
        uint(&mut symbols, 0x200); // absolute data symbol, no segment
        name(&mut symbols, label);
        symbols.extend_from_slice(&[0, 0, 0]);
    }
    let mut linking = vec![];
    name(&mut linking, "linking");
    linking.extend_from_slice(&[2, 8]);
    blob(&mut linking, &symbols);
    section(&mut bytes, 0, &linking);
    let mut objects = vec![crate::parse::parse("names.o".into(), &bytes).unwrap()];
    objects[0].symbols[1].name = storage.retain("owned".to_owned());
    let generated_name = objects[0].symbols[1].name.as_ptr();
    let input_name = objects[0].symbols[0].name.as_ptr();
    let (defs, _) = bald_test_support_par::par(|par| {
        definitions(
            par,
            &objects,
            &[true],
            &Options::default(),
            &mut vec![],
            &crate::lto::Lto::new(),
            None,
            &[],
            &[],
            (&[], &[]),
        )
    })
    .unwrap();
    let key = defs.get_key_value("borrowed").unwrap().0;
    assert_eq!(key.as_ptr(), input_name);
    assert_eq!(defs.get_key_value("owned").unwrap().0.as_ptr(), generated_name);
    objects[0].symbols[1].name = storage.retain("owned.changed".to_owned());
    drop(objects);
    assert_eq!(defs["borrowed"], (0, 0));
    assert_eq!(defs["owned"], (0, 1));
}

#[test]
fn eager_batch_keeps_first_error_and_small_work_serial() {
    let small = vec![0; 16];
    let large = vec![0; 256 * 1024];
    for threads in [1, 2, 8] {
        let opts = Options { threads: Some(threads), ..Options::default() };
        let environment = bald_env::WorkerConfig::default();
        for (bytes, count) in [(&small, 2), (&large, 1), (&large, 2)] {
            let mut pool = None;
            let mut batch = EagerInputs((0..count).map(|i| (format!("bad-{i}.o"), bytes.as_slice())).collect());
            let error =
                bald_test_support_par::par(|par| batch.parse(par, &opts, environment, &mut pool)).err().unwrap();
            assert!(format!("{error:#}").contains("bad-0.o"));
            assert!(!format!("{error:#}").contains("bad-1.o"));
            assert_eq!(pool.is_some(), threads > 1 && count > 1 && bytes.len() >= 256 * 1024);
            if let Some(pool) = &pool {
                assert_eq!(pool.current_num_threads(), threads);
            }
            assert!(batch.0.is_empty());
        }
        // Scheduling the later large object first must not change which
        // malformed input is reported first.
        let mut pool = None;
        let mut batch =
            EagerInputs(vec![("first-small.o".into(), small.as_slice()), ("later-large.o".into(), large.as_slice())]);
        let error = bald_test_support_par::par(|par| batch.parse(par, &opts, environment, &mut pool)).err().unwrap();
        assert!(format!("{error:#}").contains("first-small.o"));
        assert!(!format!("{error:#}").contains("later-large.o"));
        assert!(batch.0.is_empty());
    }
}

#[test]
fn wasm_refinement_preserves_wider_input_pool_budgets() {
    let environment = bald_env::WorkerConfig::default();
    for inputs in [129, 256, 512] {
        let opts = Options { inputs: vec![(std::path::PathBuf::new(), false); inputs], ..Options::default() };
        let bytes = 6 * 1024 * 1024;
        let expected = bald_pool::build_sized(environment, None, inputs, Some(bytes as u64), false, false)
            .unwrap()
            .current_num_threads();
        let actual = ArchivePool::new(&opts, environment, bytes).unwrap();
        assert_eq!(actual.current_num_threads(), expected);
    }
}

#[test]
fn archive_pool_lifetime_and_worker_budget() {
    // Caller registration is thread-local and deliberately lasts until
    // thread exit. Isolate each one-shot invocation from the test runner.
    for (threads, bytes) in
        [1, 2, 4, 8].into_iter().flat_map(|threads| [1024, 6 * 1024 * 1024].map(|bytes| (threads, bytes)))
    {
        std::thread::spawn(move || {
            let mut opts = Options { threads: Some(threads), ..Options::default() };
            let environment = bald_env::WorkerConfig::default();
            for _ in 0..3 {
                let pool = ArchivePool::new(&opts, environment, bytes).unwrap();
                assert!(matches!(pool, ArchivePool::Scoped(_)));
                assert_eq!(pool.current_num_threads(), threads);
                assert_eq!(rayon::current_thread_index(), None);
                assert_ne!(
                    bald_test_support_par::install(&pool, |_| std::thread::current().id()),
                    std::thread::current().id()
                );
            }
            assert_eq!(rayon::current_thread_index(), None);
            opts.lto_adapter.process_lifetime = true;
            let caller = std::thread::current().id();
            let pool = ArchivePool::new(&opts, environment, bytes).unwrap();
            assert!(matches!(pool, ArchivePool::Process(_)));
            assert_eq!(pool.current_num_threads(), threads);
            assert_eq!(rayon::current_thread_index(), Some(0));
            assert_eq!(bald_test_support_par::install(&pool, |_| std::thread::current().id()), caller);
            // Nested callers must not try to register the same thread a
            // second time, nor adopt the containing executor's lifetime.
            let nested = ArchivePool::new(&opts, environment, bytes).unwrap();
            assert!(matches!(nested, ArchivePool::Scoped(_)));
            assert_eq!(nested.current_num_threads(), threads);
        })
        .join()
        .unwrap();
    }
    for bytes in [1024, 4 * 1024 * 1024 - 1, 4 * 1024 * 1024, 8 * 1024 * 1024 - 1, 8 * 1024 * 1024, 64 * 1024 * 1024] {
        std::thread::spawn(move || {
            let mut opts = Options::default();
            let environment = bald_env::WorkerConfig::default();
            let expected = ArchivePool::new(&opts, environment, bytes).unwrap();
            let workers = expected.current_num_threads();
            if (4 * 1024 * 1024..8 * 1024 * 1024).contains(&bytes) {
                assert_eq!(workers, bald_pool::threads(environment, None).clamp(1, 8));
            }
            drop(expected);
            opts.lto_adapter.process_lifetime = true;
            let caller = std::thread::current().id();
            let pool = ArchivePool::new(&opts, environment, bytes).unwrap();
            assert!(matches!(pool, ArchivePool::Process(_)));
            assert_eq!(pool.current_num_threads(), workers);
            assert_eq!(bald_test_support_par::install(&pool, |_| std::thread::current().id()), caller);
        })
        .join()
        .unwrap();
    }
}
