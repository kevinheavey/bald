use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use std::ffi::OsStr;
use std::ops::ControlFlow;
use std::path::Path;

fn parse<'a>(program: &str, flags: &[&'a str]) -> bald_args_types::Args<'a> {
    let ControlFlow::Continue(args) = bald_test_support_par::par(|par| {
        parse_with_diagnostics_and_program(
            par,
            &Diagnostics::default(),
            flags.iter().copied().chain(["input.o"]),
            Some(OsStr::new(program)),
        )
    })
    .unwrap() else {
        panic!("unexpected print request")
    };
    args
}

#[test]
fn driver_arguments_remain_literal_operands() {
    for program in ["bald", "ld", "ld.bfd", "ld.lld"] {
        let args = parse(program, &["-o", "-flavor"]);
        assert_eq!(args.common.output, Path::new("-flavor"));
        assert_eq!(args.elf.linking.ld_lld, program != "ld.bfd");
    }
}

#[test]
fn output_and_entry_operands_cannot_rebase_the_links_paths() {
    for program in ["bald", "ld.lld", "ld64.lld"] {
        let target = if program == "ld64.lld" { &["-arch", "x86_64"][..] } else { &[] };
        for option in ["-o", "--output", "-e"] {
            let flags = [target, &[option, "--chroot=/wrong"]].concat();
            if program == "ld64.lld" && option == "--output" {
                continue;
            }
            let args = parse(program, &flags);
            assert_eq!(args.common.chroot, None, "{program} {flags:?}");
        }
    }
    let args = parse("bald", &["--chroot=/root", "-o", "--chroot=/wrong"]);
    assert_eq!(args.common.chroot.as_deref(), Some(Path::new("/root")));
    let args = parse("bald", &["-o", "--", "--chroot=/root"]);
    assert_eq!(args.common.chroot.as_deref(), Some(Path::new("/root")));
    assert_eq!(args.common.output, Path::new("--"));
}

#[test]
fn output_operands_do_not_select_an_emulation() {
    for program in ["bald", "ld", "ld.lld"] {
        for output in ["-mi386pep", "-m", "-arch"] {
            let args = parse(program, &["-o", output]);
            assert_eq!(args.common.output, Path::new(output));
            assert!(!args.macho.ld64_syntax);
            assert!(!args.pe.lld_mingw);
        }
    }
}

#[test]
fn pe_drivers_keep_the_entire_joined_library_operand() {
    use bald_args_common::InputKind;

    for (program, emulation) in
        [("ld.bfd", "i386pe"), ("ld.bfd", "i386pep"), ("ld.lld", "i386pe"), ("ld.lld", "i386pep")]
    {
        let args = parse(
            program,
            &[
                "-m",
                emulation,
                "-large-address-aware",
                "-leading-underscore",
                "-lto-library=provider",
                "-l",
                "-m",
                "-o",
                "-large-address-aware",
            ],
        );
        let libraries: Vec<_> = args
            .common
            .inputs
            .iter()
            .filter_map(|input| match &input.kind {
                InputKind::Lib(name) => Some(name.as_str()),
                InputKind::File(_) | InputKind::NativeFile(_) | InputKind::ScriptFile(_) | InputKind::Framework(_) => {
                    None
                }
            })
            .collect();
        assert_eq!(libraries, ["arge-address-aware", "eading-underscore", "to-library=provider", "-m"]);
        assert_eq!(args.common.output, Path::new("-large-address-aware"));
        assert_eq!(args.pe.large_address_aware, None);
    }
}
