use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::CetReport;
use std::ffi::OsStr;
use std::ops::ControlFlow;

#[test]
fn lld_execute_only_report_takes_strict_values_and_the_last_wins() {
    for (value, expected) in [("none", CetReport::None), ("warning", CetReport::Warning), ("error", CetReport::Error)] {
        let spelling = format!("execute-only-report={value}");
        let ControlFlow::Continue(args) =
            crate::support::driver("ld.lld", ["-z", "execute-only-report=error", "-z", &spelling, "input.o"]).unwrap()
        else {
            panic!("expected link arguments")
        };
        assert_eq!(args.elf.linking.z_flags.cet.execute_only_report, expected);
        assert_eq!(args.elf.linking.z_flags.cet.pauth_report, CetReport::None);
    }
    for value in
        ["execute-only-report", "execute-only-report=", "execute-only-report=bogus", "execute-only-report=NONE"]
    {
        let error = crate::support::driver("ld.lld", ["-z", value, "input.o"]).err().unwrap().to_string();
        let expected = format!("unknown -z execute-only-report= value: {}", value.split_once('=').map_or("", |v| v.1));
        assert!(error.contains(&expected), "{error}");
    }
    // An invalid value fails even when a later one would be valid, as in lld.
    let args = ["-z", "execute-only-report=bogus", "-z", "execute-only-report=none", "input.o"];
    assert!(crate::support::driver("ld.lld", args).is_err());
}

#[test]
fn gnu_driver_ignores_execute_only_report_with_a_warning() {
    let diagnostics = Diagnostics::default();
    let ControlFlow::Continue(args) = bald_test_support_par::par(|par| {
        parse_with_diagnostics_and_program(
            par,
            &diagnostics,
            ["-z", "execute-only-report=bogus", "input.o"].into_iter(),
            Some(OsStr::new("ld.bfd")),
        )
    })
    .unwrap() else {
        panic!("expected link arguments")
    };
    assert_eq!(args.elf.linking.z_flags.cet.execute_only_report, CetReport::None);
    assert_eq!(diagnostics.warnings(), 1);
}
