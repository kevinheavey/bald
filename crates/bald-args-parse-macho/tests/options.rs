use bald_args_parse_macho::State;
use bald_args_state::ParseState;

fn run<'a>(arg: &str, operands: &[&'a str], ld64_syntax: bool) -> (Result<bool, String>, Vec<&'a str>, Vec<String>) {
    let mut state = ParseState::default();
    state.macho.ld64_syntax = ld64_syntax;
    let mut argv = operands.iter().copied();
    let view = State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho };
    let result = bald_args_parse_macho::handle(arg, &mut argv, view).map_err(|error| error.to_string());
    (result, argv.collect(), state.macho.warnings)
}

#[test]
fn refused_ignored_and_already_done_options_keep_their_contracts() {
    let operands = ["one", "two", "sentinel"];
    let (result, rest, warnings) = run("-interposable", &operands, true);
    assert_eq!(
        result,
        Err("option -interposable is not supported by bald: calls between an image's own globals are not routed \
             through stubs"
            .into())
    );
    assert_eq!((rest.len(), warnings.len()), (3, 0));
    // Outside an ld64 command line the refusal does not apply.
    assert_eq!(run("-interposable", &operands, false).0, Ok(false));
    assert_eq!(
        run("-sectobjectsymbols", &operands, true),
        (Ok(true), vec!["sentinel"], vec!["option -sectobjectsymbols is ignored by bald: it is obsolete".to_owned()])
    );
    assert!(run("-sectobjectsymbols", &["one"], true).0.is_err());
    assert_eq!(run("-reproducible", &operands, true), (Ok(true), operands.to_vec(), Vec::new()));
    // In a GNU command line `-ld_classic` is `-l d_classic`.
    assert_eq!(run("-ld_classic", &operands, true).0, Ok(true));
    assert_eq!(run("-ld_classic", &operands, false).0, Ok(false));
    // An unknown ld64 option is not misread as a GNU joined-value prefix.
    assert_eq!(run("-bogus", &operands, true).0, Err("unknown flag: -bogus".into()));
    assert_eq!(run("-bogus", &operands, false).0, Ok(false));
}

/// clang 21 forwards its `-O` argument to the linker unchanged. Checked
/// against ld-1267: any spelling is accepted, only `-O0` does not
/// deduplicate, and the last one wins.
#[test]
fn optimization_levels_take_any_spelling_clang_accepts() {
    let level = |args: &[&str]| {
        let mut state = ParseState::default();
        state.macho.ld64_syntax = true;
        for arg in args {
            let view = State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho };
            assert!(bald_args_parse_macho::handle(arg, &mut std::iter::empty(), view).unwrap(), "{arg}");
        }
        state.macho.optimize
    };
    for on in ["-O", "-O1", "-O2", "-O9", "-O33", "-Os", "-Oz", "-Og", "-Ofast", "-Ox"] {
        assert!(level(&[on]) > 0, "{on}");
        assert!(level(&["-O0", on]) > 0, "{on}");
        assert_eq!(level(&[on, "-O0"]), 0, "{on}");
    }
    // Neither the Objective-C option nor a GNU command line is affected.
    assert_eq!(run("-Os", &[], false).0, Ok(false));
    let mut state = ParseState::default();
    state.macho.ld64_syntax = true;
    let view = State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho };
    let _ = bald_args_parse_macho::handle("-ObjC", &mut std::iter::empty(), view);
    assert_eq!(state.macho.optimize, 0);
}

#[test]
fn encryption_options_preserve_operands_and_last_value() {
    for ld64_syntax in [false, true] {
        for (flags, expected) in [
            (&["-encryptable"][..], true),
            (&["-no_encryption"][..], false),
            (&["-no_encryption", "-encryptable"][..], true),
            (&["-encryptable", "-no_encryption"][..], false),
        ] {
            let mut state = ParseState::default();
            state.macho.ld64_syntax = ld64_syntax;
            for flag in flags {
                let mut operands = ["sentinel"].into_iter();
                assert!(
                    bald_args_parse_macho::handle(
                        flag,
                        &mut operands,
                        State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho },
                    )
                    .unwrap()
                );
                assert_eq!(operands.next(), Some("sentinel"));
            }
            assert_eq!(state.macho.encryptable, Some(expected));
            assert!(state.macho.warnings.is_empty());
        }
        for flag in ["-encryptable=value", "--encryptable", "--encryptable=value"] {
            let mut state = ParseState::default();
            state.macho.ld64_syntax = ld64_syntax;
            let mut operands = ["sentinel"].into_iter();
            let result = bald_args_parse_macho::handle(
                flag,
                &mut operands,
                State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho },
            );
            assert!(!matches!(result, Ok(true)), "{flag}");
            assert_eq!(state.macho.encryptable, None);
            assert_eq!(operands.next(), Some("sentinel"));
        }
    }
}

#[test]
fn current_llvm_policies_preserve_values_and_operand_consumption() {
    for ld64_syntax in [false, true] {
        let mut state = ParseState::default();
        state.macho.ld64_syntax = ld64_syntax;
        for flag in [
            "--separate-cstring-literal-sections",
            "--no-separate-cstring-literal-sections",
            "--keep-icf-stabs",
            "--disable_verify",
            "--cs-profile-generate",
            "--pgo-warn-mismatch",
            "--no-pgo-warn-mismatch",
            "--warn-thin-archive-missing-members",
            "--cs-profile-path=profile",
        ] {
            let mut operands = ["sentinel"].into_iter();
            assert!(
                bald_args_parse_macho::handle(
                    flag,
                    &mut operands,
                    State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho },
                )
                .unwrap(),
                "{flag}"
            );
            assert_eq!(operands.next(), Some("sentinel"), "{flag}");
            if flag.contains("cstring") {
                assert_eq!(state.macho.separate_cstring_literals, flag == "--separate-cstring-literal-sections");
            }
        }
        assert!(state.macho.keep_icf_stabs);
        assert!(state.macho.warnings.is_empty());
        for values in [&[][..], &["profile", "sentinel"][..]] {
            let mut operands = values.iter().copied();
            let result = bald_args_parse_macho::handle(
                "--cs-profile-path",
                &mut operands,
                State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho },
            );
            assert_eq!(result.is_ok(), !values.is_empty());
            if !values.is_empty() {
                assert_eq!(operands.next(), Some("sentinel"));
            }
        }
        assert_eq!(
            state.macho.lld_lto.iter().flat_map(|(_, options)| options).collect::<Vec<_>>(),
            ["cs-profile-generate", "-no-pgo-warn-mismatch", "cs-profile-path=profile", "cs-profile-path=profile"]
        );
        // The slop option accepts only its joined spelling.
        {
            let flag = "--slop_scale";
            let mut operands = ["sentinel"].into_iter();
            assert!(
                !bald_args_parse_macho::handle(
                    flag,
                    &mut operands,
                    State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho },
                )
                .unwrap()
            );
            assert_eq!(operands.next(), Some("sentinel"));
        }
    }
}

#[test]
fn selector_stub_options_preserve_operands_and_last_value() {
    for (flags, small) in [
        (&["-objc_stubs_small"][..], true),
        (&["-objc_stubs_fast", "-objc_stubs_small"][..], true),
        (&["-objc_stubs_small", "-objc_stubs_fast"][..], false),
    ] {
        let mut state = ParseState::default();
        for flag in flags {
            let mut operands = ["sentinel"].into_iter();
            assert!(
                bald_args_parse_macho::handle(
                    flag,
                    &mut operands,
                    State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho },
                )
                .unwrap()
            );
            assert_eq!(operands.next(), Some("sentinel"));
        }
        assert_eq!(state.macho.objc_stubs_small, small);
    }
}

/// Feeds an ld64 command line through the Mach-O parser, every argument
/// claimed; returns the Mach-O state.
fn claim_all(args: &[&str]) -> Result<ParseState<'static>, String> {
    let mut state = ParseState::default();
    state.macho.ld64_syntax = true;
    let mut argv = args.iter().copied();
    while let Some(arg) = argv.next() {
        let view = State { common: &mut state.common, elf_link: &mut state.elf_link, macho: &mut state.macho };
        let claimed = bald_args_parse_macho::handle(arg, &mut argv, view).map_err(|error| error.to_string())?;
        assert!(claimed, "{arg} was not claimed");
    }
    Ok(state)
}

/// Balanced-partitioning spellings, deprecated ones included, are aliases
/// whose last value wins; only a request that would reorder is left.
#[test]
fn balanced_order_options_keep_the_last_request() {
    for (args, enabled, code) in [
        (&["--bp-compression-sort=none"][..], false, false),
        (&["--compression-sort=function"], true, true),
        (&["--compression-sort=function", "--bp-compression-sort=none"], false, false),
        (&["--bp-compression-sort=none", "--bp-compression-sort=data"], true, false),
        (&["--bp-startup-sort=function", "--bp-startup-sort=none"], false, false),
        (&["--bp-startup-sort=function"], true, true),
        (&["--irpgo-profile-sort", "p.profdata"], true, true),
        (&["--verbose-bp-section-orderer"], false, false),
    ] {
        let options = claim_all(args).unwrap().common.orders.balanced;
        assert_eq!((options.enabled(), options.orders_code()), (enabled, code), "{args:?}");
    }
    let state = claim_all(&["--irpgo-profile", "p.profdata", "--irpgo-profile=q.profdata"]).unwrap();
    assert_eq!(state.common.orders.temporal_profile.as_deref(), Some("q.profdata"));
    assert!(!state.common.orders.balanced.startup);
    let state = claim_all(&["--compression-sort-startup-functions"]).unwrap();
    assert!(state.common.orders.balanced.startup_compression);
    let state =
        claim_all(&["--bp-compression-sort-startup-functions", "--no-compression-sort-startup-functions"]).unwrap();
    assert!(!state.common.orders.balanced.startup_compression);
    let error = claim_all(&["--compression-sort=bogus"]).err().unwrap();
    assert_eq!(error, "unknown value `bogus` for --bp-compression-sort=");
    assert!(claim_all(&["--bp-startup-sort=data"]).is_err());
    assert!(claim_all(&["--irpgo-profile"]).is_err());
}

/// ld64.lld writes one LC_SUB_CLIENT per name, in first-seen order.
#[test]
fn allowable_clients_are_deduplicated_in_order() {
    let state = claim_all(&["-allowable_client", "B", "-allowable_client", "A", "-allowable_client", "B"]).unwrap();
    assert_eq!(state.macho.allowable_clients, ["B", "A"]);
}

/// As in ld64.lld the last of a refused option and its negation wins, so
/// `-objc_category_merging -no_objc_category_merging` asks for nothing.
#[test]
fn negated_refused_options_keep_the_last_request() {
    for (args, refused) in [
        (&["-objc_category_merging", "-no_objc_category_merging"][..], None),
        (&["-no_objc_category_merging", "-objc_category_merging"], Some("-objc_category_merging")),
        (&["-objc_relative_method_lists", "-no_objc_relative_method_lists"], None),
        (&["-no_objc_relative_method_lists", "-objc_relative_method_lists"], Some("-objc_relative_method_lists")),
        (&["--tail-merge-strings", "--no-tail-merge-strings"], None),
        (&["--tail-merge-strings", "-no_objc_category_merging"], Some("--tail-merge-strings")),
        (&["--no-tail-merge-strings"], None),
    ] {
        let state = claim_all(args).unwrap();
        assert_eq!(state.macho.negatable_refusals.refused().map(|(option, _)| option), refused, "{args:?}");
    }
}
