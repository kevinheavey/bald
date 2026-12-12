use std::ops::ControlFlow;

fn parse_as(program: &str, options: &[&'static str]) -> bald_args_elf::DiagnosticsArgs {
    let argv = options.iter().copied().chain(["a.o"]);
    let ControlFlow::Continue(args) = crate::support::driver(program, argv).unwrap() else { panic!("expected a link") };
    args.elf.diagnostics
}

/// LLD 23 accepts `--warn-execstack` and `--warn-shared-textrel` and
/// ignores them.
#[test]
fn lld_ignores_gnu_warn_execstack_and_warn_shared_textrel() {
    let plain = parse_as("ld.lld", &[]);
    let given = parse_as("ld.lld", &["--warn-execstack", "--warn-shared-textrel"]);
    assert_eq!(given.warn_execstack, plain.warn_execstack);
    assert_eq!(given.warn_execstack_explicit, plain.warn_execstack_explicit);
    assert_eq!(given.warn_textrel, plain.warn_textrel);
    let gnu = parse_as("ld.bfd", &["--warn-execstack", "--warn-shared-textrel"]);
    assert!(gnu.warn_execstack_explicit);
    assert_eq!(gnu.warn_textrel, Some(true));
}
