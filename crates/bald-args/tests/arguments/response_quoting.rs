#[test]
fn lld_response_quoting_forms_consume_exactly_their_operand() {
    for program in ["ld.lld", "bald-elf"] {
        for option in [
            vec!["--rsp-quoting=windows"],
            vec!["--rsp-quoting=posix"],
            vec!["--rsp-quoting", "windows"],
            vec!["--rsp-quoting", "posix"],
        ] {
            let mut argv = option;
            argv.push("input.o");
            assert!(crate::support::driver(program, argv.iter().copied()).is_ok(), "{program} {argv:?}");
        }
    }
}

#[test]
fn gnu_and_invalid_quoting_forms_still_fail() {
    for (program, argv) in [
        ("ld.bfd", vec!["--rsp-quoting=windows", "input.o"]),
        ("ld.bfd", vec!["--rsp-quoting=posix", "input.o"]),
        ("ld.bfd", vec!["--rsp-quoting", "windows", "input.o"]),
        ("ld.lld", vec!["--rsp-quoting=bogus", "input.o"]),
        ("ld.lld", vec!["--rsp-quoting", "bogus", "input.o"]),
        ("ld.lld", vec!["--rsp-quoting"]),
    ] {
        assert!(crate::support::driver(program, argv).is_err());
    }
}
