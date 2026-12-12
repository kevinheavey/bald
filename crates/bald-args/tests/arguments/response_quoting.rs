use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use std::ffi::OsStr;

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
            assert!(
                bald_test_support_par::par(|par| parse_with_diagnostics_and_program(
                    par,
                    &Diagnostics::default(),
                    argv.iter().copied(),
                    Some(OsStr::new(program))
                ))
                .is_ok(),
                "{program} {argv:?}"
            );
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
        assert!(
            bald_test_support_par::par(|par| parse_with_diagnostics_and_program(
                par,
                &Diagnostics::default(),
                argv.into_iter(),
                Some(OsStr::new(program))
            ))
            .is_err()
        );
    }
}
