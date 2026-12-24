use std::ops::ControlFlow;

#[test]
fn gnu_toc_sort_is_enabled_by_default_and_the_last_option_wins() {
    for (flags, disabled) in [
        (vec!["input.o"], false),
        (vec!["--no-toc-sort", "input.o"], true),
        (vec!["--no-toc-sort", "--toc-sort", "input.o"], false),
        (vec!["--toc-sort", "--no-toc-sort", "input.o"], true),
    ] {
        let parsed = crate::support::driver("ld", flags).unwrap();
        let ControlFlow::Continue(args) = parsed else { panic!("unexpected print request") };
        assert_eq!(args.elf.layout.control.no_toc_sort, disabled);
    }
}

#[test]
fn gnu_no_multi_toc_keeps_one_toc() {
    for (flags, one) in [(vec!["input.o"], false), (vec!["--no-multi-toc", "input.o"], true)] {
        let ControlFlow::Continue(args) = crate::support::driver("ld", flags).unwrap() else { panic!("no link") };
        assert_eq!(args.elf.layout.control.no_multi_toc, one);
    }
}
