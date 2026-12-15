use bald_wasm_args::parse;

#[test]
fn no_threads_is_one_worker_and_the_last_worker_control_wins() {
    for (flags, expected) in [
        (vec!["--no-threads"], 1),
        (vec!["--threads=2", "--no-threads"], 1),
        (vec!["--no-threads", "--threads=2"], 2),
        (vec!["--threads=0x2", "--no-threads"], 1),
    ] {
        let args = [&["-o", "out.wasm", "a.o"], flags.as_slice()].concat();
        assert_eq!(parse(&args, false).unwrap().unwrap().0.threads, Some(expected), "{flags:?}");
    }
    assert!(parse(&["-o", "out.wasm", "a.o", "--no-threads=true"], false).is_err());
}

#[test]
fn the_no_threads_literal_remains_an_operand() {
    let (opts, _) = parse(&["-o", "--no-threads", "a.o", "--threads=2"], false).unwrap().unwrap();
    assert_eq!(opts.threads, Some(2));
    assert_eq!(opts.module.output.to_str(), Some("--no-threads"));
}

#[test]
fn lto_adapters_reuse_pool_width_unless_explicitly_overridden() {
    let mut opts = bald_wasm_options::Options::default();
    assert_eq!(opts.lto_workers(4), 4);
    assert_eq!(opts.lto_workers(1), 1);
    opts.threads = Some(2);
    assert_eq!(opts.lto_workers(8), 2);
    for (flags, linker, jobs) in [
        (&["--threads=010"][..], 8, 10),
        (&["--threads=0x2", "--thinlto-jobs=6"], 2, 6),
        (&["--thinlto-jobs=0", "--threads=2"], 2, 0),
        (&["--threads=2", "--thinlto-jobs="], 2, 0),
    ] {
        let args = [&["-o", "out", "a.o"][..], flags].concat();
        let (opts, _) = parse(&args, false).unwrap().unwrap();
        assert_eq!(opts.threads, Some(linker));
        assert_eq!(opts.lto_workers(4), jobs);
    }
}

#[test]
fn thinlto_cache_policy_is_checked_without_bitcode_as_wasm_ld_checks_it() {
    for policy in ["--thinlto-cache-policy=bogus", "--thinlto-cache-policy=prune_interval=5x"] {
        let error = parse(&["-o", "out.wasm", "a.o", policy], false).err().unwrap();
        assert!(error.to_string().starts_with("--thinlto-cache-policy: invalid cache policy: "), "{error}");
    }
    let args = ["-o", "out.wasm", "a.o", "--thinlto-cache-policy", "prune_interval=1h::cache_size=50%"];
    let (opts, _) = parse(&args, false).unwrap().unwrap();
    assert_eq!(opts.lto_adapter.cache_policy.as_deref(), Some("prune_interval=1h::cache_size=50%"));
}
