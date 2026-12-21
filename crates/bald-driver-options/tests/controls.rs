use bald_driver_options::Driver;
use bald_driver_options::scan::{Options, controls};

#[test]
fn only_candidates_after_the_first_word_need_a_driver() {
    for (args, expected) in [(&[][..], &[][..]), (&["input.o", "more.o"], &[]), (&["--help", "input.o"], &["--help"])] {
        let found = controls(args, || panic!("unneeded driver for {args:?}"), |w| w == "--help");
        assert_eq!(found.collect::<Vec<_>>(), expected);
    }
}

#[test]
fn a_truncated_scan_finds_exactly_the_visible_candidates() {
    let wanted = |s: &str| matches!(s, "--help" | "--version" | "--threads" | "4" | "/?");
    let cases: &[&[&str]] = &[
        &["--help", "-o", "--version", "trailing"],
        &["-o", "--", "--version", "--", "/?"],
        &["--threads", "8", "trailing"],
        &["--threads", "4", "--help", "operand"],
        &["-G", "4", "--version", "input.o"],
        &["-sectcreate", "x", "y", "--version", "trailing"],
        &["--", "--version"],
    ];
    for driver in [
        Driver::Native,
        Driver::Gnu,
        Driver::Ld,
        Driver::GnuPe,
        Driver::Elf,
        Driver::Macho,
        Driver::Coff,
        Driver::Mingw,
    ] {
        for &args in cases {
            let expected = Options::new(args, driver).map(|(head, _)| head).filter(|s| wanted(s));
            let mut selected = false;
            let found = controls(
                args,
                || {
                    selected = true;
                    driver
                },
                wanted,
            );
            assert_eq!(selected, args.iter().skip(1).any(|s| wanted(s)));
            assert!(found.eq(expected), "{driver:?} {args:?}");
        }
    }
}
