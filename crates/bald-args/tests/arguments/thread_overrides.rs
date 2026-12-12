use std::ops::ControlFlow;

#[test]
fn a_later_gold_worker_count_replaces_an_earlier_llvm_job_count() {
    for program in ["bald", "ld"] {
        for options in [
            vec!["--threads=0x2", "--thread-count=2"],
            vec!["--threads=0x2", "--thread-count", "2"],
            vec!["--threads=0x2", "-thread-count", "0x2"],
        ] {
            let args = [options.clone(), vec!["input.o"]].concat();
            let ControlFlow::Continue(args) = crate::support::driver(program, args).unwrap() else {
                panic!("unexpected print request")
            };
            assert_eq!(args.common.threads, Some(2), "{program} {options:?}");
        }
        // An advisory phase count does not replace the real worker control.
        for options in [["--thread-count=2", "--threads=0x2"], ["--threads=0x2", "--thread-count-initial=2"]] {
            let error = crate::support::driver(program, options.into_iter().chain(["input.o"]))
                .err()
                .expect("an active invalid job count was ignored");
            assert!(error.to_string().contains("invalid job count: 0x2"), "{program}: {error}");
        }
    }
}

#[test]
fn explicit_thinlto_jobs_override_only_the_fallback() {
    for options in [["--thinlto-jobs=3", "--threads=0x2", "input.o"], ["--threads=0x2", "--thinlto-jobs=3", "input.o"]]
    {
        let result = crate::support::driver("ld.lld", options).unwrap();
        let ControlFlow::Continue(args) = result else { panic!("expected a link") };
        assert_eq!(args.common.threads, Some(2));
    }
}
