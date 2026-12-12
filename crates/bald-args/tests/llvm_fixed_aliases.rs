use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use std::ffi::OsStr;

#[test]
fn llvm_fixed_operand_aliases_reach_the_same_parser_state_as_their_expansion() {
    let fixture = include_str!("../../bald-driver-options/tests/data/llvm-fixed-aliases.txt");
    for line in fixture.lines().filter(|line| !line.starts_with('#')) {
        let mut fields = line.split_whitespace();
        let driver = fields.next().unwrap();
        let expanded = fields.next().unwrap();
        let (program, input) = match driver {
            "COFF" => ("lld-link", "a.obj"),
            "ELF" => ("ld.lld", "a.o"),
            "MachO" => ("ld64.lld", "a.o"),
            _ => panic!("unreviewed fixed alias for {driver}"),
        };
        let competing = match expanded {
            "/swaprun:cd" => "/swaprun:net",
            "/swaprun:net" => "/swaprun:cd",
            "--build-id=sha1" => "--build-id=md5",
            "--call-graph-profile-sort=none" => "--call-graph-profile-sort=hfsort",
            "--color-diagnostics=always" => "--color-diagnostics=never",
            "--color-diagnostics=never" => "--color-diagnostics=always",
            "--power10-stubs=yes" => "--power10-stubs=no",
            "--power10-stubs=no" => "--power10-stubs=yes",
            "--icf=none" => "--icf=all",
            _ => panic!("unreviewed expansion {expanded}"),
        };
        for alias in fields {
            for (alias_args, expanded_args) in [
                (vec![alias, input], vec![expanded, input]),
                (vec![alias, competing, input], vec![expanded, competing, input]),
                (vec![competing, alias, input], vec![competing, expanded, input]),
            ] {
                let observe = |argv: &[&str]| {
                    let diagnostics = Diagnostics::default();
                    let args = bald_test_support_par::par(|par| {
                        parse_with_diagnostics_and_program(
                            par,
                            &diagnostics,
                            argv.iter().copied(),
                            Some(OsStr::new(program)),
                        )
                    })
                    .unwrap_or_else(|error| panic!("{program} {argv:?}: {error}"))
                    .continue_value()
                    .unwrap();
                    (
                        args.pe.swaprun_cd,
                        args.pe.swaprun_net,
                        args.elf.layout.build_id,
                        args.elf.optimization.call_graph_profile_sort,
                        args.elf.optimization.power10_stubs,
                        args.common.icf,
                        args.macho.deduplicate,
                        diagnostics.color_enabled(),
                    )
                };
                assert_eq!(
                    observe(&alias_args),
                    observe(&expanded_args),
                    "{program} {alias_args:?} vs {expanded_args:?}"
                );
            }
        }
    }
}
