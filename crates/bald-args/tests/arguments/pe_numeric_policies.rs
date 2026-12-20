use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use std::ffi::OsStr;
use std::ops::ControlFlow;

fn parse<'a>(program: &str, args: &'a [&'a str]) -> anyhow::Result<Args<'a>> {
    let ControlFlow::Continue(args) = crate::support::driver(program, args.iter().copied().chain(["input.o"]))? else {
        panic!("unexpected print request")
    };
    Ok(args)
}

#[test]
fn mingw_version_grammar_follows_the_selected_frontend() {
    for (value, gnu, lld) in [("010", 8, 10), ("65536", 0, 0), ("65537", 1, 1), ("4294967295", 65535, 65535)] {
        for (program, expected) in [("ld", gnu), ("ld.lld", lld)] {
            for option in
                ["--major-os-version", "--minor-os-version", "--major-subsystem-version", "--minor-subsystem-version"]
            {
                let options = ["-m", "i386pep", option, value];
                let args = parse(program, &options).unwrap();
                let actual = match option {
                    "--major-os-version" => args.pe.header.os_version.0,
                    "--minor-os-version" => args.pe.header.os_version.1,
                    "--major-subsystem-version" => args.pe.header.subsystem_version.0,
                    _ => args.pe.header.subsystem_version.1,
                };
                assert_eq!(actual, expected, "{program} {option} {value}");
            }
        }
    }
    for value in ["+7", " 7", "0x10", "-1"] {
        assert!(parse("ld", &["-m", "i386pep", "--major-os-version", value]).is_ok());
        assert!(parse("ld.lld", &["-m", "i386pep", "--major-os-version", value]).is_err());
    }
    // Both LLD 18 and pinned LLD 23 accept but ignore these MinGW options.
    let args =
        parse("ld.lld", &["-m", "i386pep", "--major-image-version=junk", "--minor-image-version=65537"]).unwrap();
    assert_eq!(args.pe.header.image_version, (0, 0));
    assert_eq!(parse("ld", &["-m", "i386pep", "--major-image-version=65537"]).unwrap().pe.header.image_version.0, 1);
}

#[test]
fn repeated_mingw_options_reset_only_the_lld_omitted_fields() {
    for (program, commit, version) in [("ld", 0x2000, (6, 1)), ("ld.lld", 0x1000, (6, 0))] {
        let args = parse(
            program,
            &[
                "-m",
                "i386pep",
                "--stack=0x200000,0x2000",
                "--stack=0x300000",
                "--heap=0x200000,0x2000",
                "--heap=0x300000",
                "--subsystem=console:6.1",
                "--subsystem=windows",
            ],
        )
        .unwrap();
        assert_eq!((args.pe.header.stack_reserve, args.pe.header.stack_commit), (0x300000, commit));
        assert_eq!((args.pe.header.heap_reserve, args.pe.header.heap_commit), (0x300000, commit));
        assert_eq!(args.pe.header.subsystem_version, version, "{program}");
    }
    assert_eq!(
        parse("ld.lld", &["-m", "i386pep", "--subsystem=console:010.1"]).unwrap().pe.header.subsystem_version,
        (10, 1)
    );
}

#[test]
fn mingw_numbers_preserve_native_whitespace_and_sign_rules() {
    for option in ["--stack", "--heap", "--file-alignment", "--section-alignment", "--major-os-version", "--image-base"]
    {
        for value in ["512 ", "512\t", "\u{a0}512", "512\u{2003}"] {
            for program in ["ld", "ld.lld"] {
                assert!(
                    parse(program, &[option, value, "-m", "i386pep"]).is_err()
                        == (program == "ld.lld"
                            || matches!(option, "--stack" | "--heap")
                            || value.starts_with('\u{a0}')),
                    "{program} {option} {value:?}"
                );
            }
        }
        for value in ["+512", " 512", "\t512"] {
            assert!(parse("ld", &[option, value, "-m", "i386pep"]).is_ok(), "{option} {value:?}");
            assert!(parse("ld.lld", &[option, value, "-m", "i386pep"]).is_err(), "{option} {value:?}");
        }
    }
}

#[test]
fn lld_link_versions_read_decimal_u32_before_narrowing() {
    for option in ["/version:", "/osversion:", "/subsystem:console,"] {
        for (value, expected) in
            [("65536.2", (0, 2)), ("4294967295.4294967295", (65535, 65535)), ("3.", (3, 0)), ("010.1", (10, 1))]
        {
            let joined = format!("{option}{value}");
            let options = [joined.as_str()];
            let args = parse("lld-link", &options).unwrap();
            let actual = if option == "/version:" {
                args.pe.header.image_version
            } else if option == "/osversion:" {
                args.pe.header.os_version
            } else {
                args.pe.header.subsystem_version
            };
            assert_eq!(actual, expected, "{joined}");
        }
        for value in ["+1.2", "-1.2", "4294967296.0", "1.+2", ".2", "1.2 "] {
            assert!(parse("lld-link", &[&format!("{option}{value}")]).is_err(), "{option}{value}");
        }
    }
}

#[test]
fn a_seeded_auto_image_base_uses_the_final_gnu_emulation_before_input() {
    let flag = "-enable-auto-image-base=0x30000000";
    let program = Some(OsStr::new("x86_64-w64-mingw32-ld.bfd"));
    let diagnostics = Diagnostics::default();
    let parse = |words: &[&str]| {
        bald_test_support_par::par(|par| {
            parse_with_diagnostics_and_program(par, &diagnostics, words.iter().copied(), program)
        })
        .map(|outcome| matches!(outcome, ControlFlow::Break(_)))
    };
    for words in [
        vec![flag, "--version"],
        vec!["-mi386pe", "absent.obj", flag, "-m", "i386pep"],
        vec![flag, "--large-address-aware", "-mi386pep"],
    ] {
        assert_eq!(parse(&words).unwrap_err().to_string(), format!("unrecognized option: {flag}"));
    }
    assert!(parse(&["--version", flag]).unwrap());
    assert!(parse(&[flag, "-mi386pe", "--version"]).unwrap());
    assert!(parse(&["--enable-auto-image-base", "--version"]).unwrap());
}

#[test]
fn llvm_checks_only_the_winning_stack_and_heap_operands() {
    for (program, prefix, stack, heap) in
        [("lld-link", &[][..], "/STACK:", "/HEAP:"), ("ld.lld", &["-m", "i386pep"][..], "--stack=", "--heap=")]
    {
        let command = |operands: &[(&str, &str)]| {
            let words: Vec<_> = operands.iter().map(|(option, value)| format!("{option}{value}")).collect();
            let args: Vec<_> = prefix.iter().copied().chain(words.iter().map(String::as_str)).collect();
            parse(program, &args).map(|args| {
                (
                    args.pe.header.stack_reserve,
                    args.pe.header.stack_commit,
                    args.pe.header.heap_reserve,
                    args.pe.header.heap_commit,
                )
            })
        };
        assert_eq!(command(&[(stack, ""), (heap, "bad"), (stack, "9,"), (heap, "0,3")]).unwrap(), (9, 4096, 0, 3));
        for operands in [[(stack, "bad-stack"), (heap, "bad-heap")], [(heap, "bad-heap"), (stack, "bad-stack")]] {
            assert_eq!(command(&operands).unwrap_err().to_string(), "invalid number: bad-stack");
        }
        assert_eq!(
            command(&[(stack, "bad"), (heap, "bad-heap"), (stack, "1")]).unwrap_err().to_string(),
            "invalid number: bad-heap"
        );
    }
    for flags in [["--stack=bad", "--Xlink=/stack:9"], ["--Xlink=/stack:9", "--stack=bad"]] {
        assert_eq!(parse("ld.lld", &["-m", "i386pep", flags[0], flags[1]]).unwrap().pe.header.stack_reserve, 9);
    }
    for flags in [["--stack=bad", "--stack=9"], ["--heap=9,", "--heap=1"]] {
        assert!(parse("ld", &["-m", "i386pep", flags[0], flags[1]]).is_err());
    }
}

#[test]
fn help_with_a_selected_pe_driver_bypasses_size_value_validation() {
    for (program, args) in [
        ("bald", &["/entry:entry", "/STACK:bad", "/?"][..]),
        ("lld-link", &["/STACK:bad", "/?"][..]),
        ("ld.lld", &["-m", "i386pep", "--heap=bad", "--help"][..]),
    ] {
        let result = crate::support::driver(program, args.iter().copied()).unwrap();
        assert!(matches!(result, ControlFlow::Break(help) if !help.is_empty()));
    }
}

#[test]
fn coff_relocation_conflicts_precede_the_winning_size_error() {
    let conflict = "/FIXED must not be specified with /DYNAMICBASE";
    let flags = ["/HEAP:bad-heap", "/FIXED", "/STACK:bad-stack", "/DYNAMICBASE"];
    assert_eq!(
        parse("lld-link", &flags).map(|_| ()).unwrap_err().to_string(),
        format!("{conflict}\ninvalid number: bad-stack")
    );
    let mut command = flags.to_vec();
    command.extend(["/STACK:1", "/ERRORLIMIT:1"]);
    assert_eq!(
        parse("lld-link", &command).map(|_| ()).unwrap_err().to_string(),
        format!("{conflict}\ntoo many errors emitted, stopping now (use /errorlimit:0 to see all errors)")
    );
    for last in ["-ERRORLIMIT:1", "-?ErrorLimit:1", "/?errorlimit:1", "/errorlimit:1"] {
        assert!(
            parse("bald", &["/FIXED", "/DYNAMICBASE", "/STACK:bad", "/ERRORLIMIT:0", last])
                .map(|_| ())
                .unwrap_err()
                .to_string()
                .ends_with("(use /errorlimit:0 to see all errors)")
        );
    }
    assert!(
        parse(
            "ld.lld",
            &["-m", "i386pep", "--Xlink=/fixed", "--Xlink=/dynamicbase", "--stack=bad", "--Xlink=/errorlimit:1"]
        )
        .map(|_| ())
        .unwrap_err()
        .to_string()
        .ends_with("(use --error-limit=0 to see all errors)")
    );
    command.push("/ERRORLIMIT:0");
    assert_eq!(
        parse("lld-link", &command).map(|_| ()).unwrap_err().to_string(),
        format!("{conflict}\ninvalid number: bad-heap")
    );
    command.push("/HEAP:1");
    assert_eq!(parse("lld-link", &command).map(|_| ()).unwrap_err().to_string(), conflict);
}

#[test]
fn mingw_information_requests_precede_forwarded_coff_validation() {
    for switch in ["--help", "--version"] {
        let flags = ["-m", "i386pep", "--Xlink=/fixed", "--Xlink=/dynamicbase", "--heap=invalid", switch];
        let result = crate::support::driver("ld.lld", flags).unwrap();
        assert!(matches!(result, ControlFlow::Break(text) if !text.is_empty()));
    }
}

#[test]
fn only_the_final_coff_error_limit_is_validated() {
    for program in ["lld-link", "bald"] {
        let ok = parse(program, &["/subsystem:console", "/errorlimit:bad", "-?errorlimit:2"]).unwrap();
        assert_eq!(ok.elf.diagnostics.error_limit, 2);
        let error = parse(program, &["/errorlimit:1", "/fixed", "/dynamicbase", "/stack:S", "/errorlimit:bad"])
            .map(|_| ())
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "/errorlimit: number expected, but got bad\n/FIXED must not be specified with /DYNAMICBASE\ninvalid number: S"
        );
        assert_eq!(
            parse(program, &["/errorlimit:first", "/errorlimit:second"]).map(|_| ()).unwrap_err().to_string(),
            "/errorlimit: number expected, but got second"
        );
    }
}

#[test]
fn mingw_reports_the_forwarded_spelling_and_accepts_a_later_limit() {
    let command = ["-m", "i386pep", "--Xlink", "-?ErrorLimit:bad"];
    let error = parse("ld.lld", &command).map(|_| ()).unwrap_err();
    assert_eq!(error.to_string(), "-?ErrorLimit: number expected, but got bad");
    let mut recovered = command.to_vec();
    recovered.push("-Xlink=/errorlimit:0");
    assert_eq!(parse("ld.lld", &recovered).unwrap().elf.diagnostics.error_limit, 0);
}

#[test]
fn automatic_coff_information_describes_the_selected_driver() {
    for (option, expected) in [("/?", "/out:"), ("--version", "LLD")] {
        let result = crate::support::driver("bald", ["/subsystem:console", option]).unwrap();
        let ControlFlow::Break(text) = result else { panic!("expected information") };
        assert!(text.contains(expected), "{text}");
        assert!(!text.contains("compatible with GNU linkers"), "{text}");
    }
}

#[test]
fn winning_operand_errors_precede_order_file_access() {
    let order = "/order:@missing-order-file";
    for operand in ["/stack:bad", "/heap:bad", "/base:bad", "/pdbpagesize:bad"] {
        for pair in [[operand, order], [order, operand]] {
            let direct = ["/debug", pair[0], pair[1]];
            let forwarded = ["-m", "i386pep", "--Xlink=/debug", "--Xlink", pair[0], "--Xlink", pair[1]];
            for (driver, args) in [("lld-link", &direct[..]), ("ld.lld", &forwarded[..])] {
                let error = parse(driver, args).err().expect("invalid operand");
                assert_eq!(error.to_string(), "invalid number: bad", "{driver} {args:?}");
            }
        }
    }
    // A disabled PDB discards the page-size error, so this time the
    // winning order file really is the problem.
    let flags = ["/pdbpagesize:bad", order];
    let error = parse("lld-link", &flags).err().expect("missing order file");
    assert!(error.to_string().contains("missing-order-file"), "{error}");
}
