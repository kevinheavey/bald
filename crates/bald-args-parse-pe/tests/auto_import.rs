use bald_args_pe::PeArgs;
use bald_args_state::pe_sizes::SizeErrors;

#[test]
fn gnu_auto_import_preserves_operand_ownership_and_the_first_pe_option() {
    let requests = [None, Some(false), Some(true)];
    for (flag, enabled) in [("--enable-auto-import", true), ("--disable-auto-import", false)] {
        for prior in requests {
            for runtime in [false, true] {
                for lld in [false, true] {
                    for i386 in [None, Some(false), Some(true)] {
                        for first in [None, Some("--dll")] {
                            let mut options = PeArgs {
                                auto_import: prior,
                                disable_runtime_pseudo_reloc: !runtime,
                                gnu_pe_option: first.map(str::to_owned),
                                ..PeArgs::default()
                            };
                            let mut words = std::iter::from_fn(|| panic!("{flag} read the next argument"));
                            assert!(
                                bald_args_parse_pe::handle(
                                    (flag, flag),
                                    &mut words,
                                    lld,
                                    i386,
                                    &mut options,
                                    &mut SizeErrors::default()
                                )
                                .unwrap()
                            );
                            assert_eq!(options.auto_import, Some(enabled));
                            assert_eq!(options.eager_auto_import(), enabled);
                            assert_eq!(!options.disable_runtime_pseudo_reloc, runtime);
                            assert_eq!(options.gnu_pe_option.as_deref(), first.or(Some(flag)));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn exclusions_append_to_the_right_list_and_consume_only_the_operand() {
    for lld in [false, true] {
        for joined in [false, true] {
            for flag in ["--exclude-symbols", "--exclude-modules-for-implib"] {
                let operand = ",λ:β,,z,z,:";
                let mut pe = PeArgs {
                    lld_mingw: lld,
                    excluded_symbols: vec!["old".to_owned()],
                    excluded_modules: vec!["old".to_owned()],
                    ..PeArgs::default()
                };
                let arg = if joined { format!("{flag}={operand}") } else { flag.to_owned() };
                let mut rest = (!joined).then_some(operand).into_iter().chain(["next"]);
                assert!(
                    bald_args_parse_pe::handle(
                        (&arg, &arg),
                        &mut rest,
                        lld,
                        Some(true),
                        &mut pe,
                        &mut SizeErrors::default()
                    )
                    .unwrap()
                );
                assert_eq!(rest.next(), Some("next"));
                let (selected, other) = if flag == "--exclude-symbols" {
                    (pe.excluded_symbols, pe.excluded_modules)
                } else {
                    (pe.excluded_modules, pe.excluded_symbols)
                };
                assert_eq!(other, ["old"]);
                if lld {
                    assert_eq!(selected, ["old", "λ:β", "z", "z", ":"]);
                } else {
                    assert_eq!(selected, ["old", "λ", "β", "z", "z"]);
                }
            }
        }
    }
}
