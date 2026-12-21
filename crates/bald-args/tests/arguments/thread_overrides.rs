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

#[test]
fn only_a_visible_later_thread_option_clears_an_invalid_count() {
    use crate::support::parsed::parsed;

    for later in [vec!["--threads=2"], vec!["--threads", "2"]] {
        let args = [vec!["--threads=bad"], later, vec!["a.o"]].concat();
        assert_eq!(parsed("ld.lld", &args).unwrap().common.threads, Some(2));
    }
    for before in ["-o", "-e", "-L", "-l"] {
        let error = parsed("ld.lld", &["--threads=bad", before, "--threads=2", "a.o"])
            .err()
            .expect("operand consumed as an option");
        assert!(error.to_string().contains("got bad"), "{before}: {error}");
    }
}

#[test]
fn a_bare_gnu_thread_switch_peeks_but_llvm_always_takes_the_next_word() {
    use crate::support::parsed::parsed;

    let options = ["--threads=3", "--threads", "-shared", "a.o"];
    let args = parsed("ld.bfd", &options).unwrap();
    assert_eq!(args.common.threads, None);
    assert!(args.common.shared);
    let error = parsed("ld.lld", &options).err().expect("missing numeric error");
    assert!(error.to_string().contains("got -shared"), "{error}");
    for value in ["09", "0b22", "0x0", "18446744073709551616"] {
        let error = parsed("ld.bfd", &["--threads", value, "a.o"]).err().expect("invalid count accepted");
        assert!(error.to_string().contains(&format!("got {value}")), "{error}");
    }
}
