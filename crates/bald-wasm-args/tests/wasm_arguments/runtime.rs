use bald_wasm_args::parse;
use bald_wasm_options::{AbiSymbol, Options, SyntheticGlobal};

fn options(switches: &[&str]) -> Options {
    let mut args = vec!["input.o", "-o", "out.wasm"];
    args.extend_from_slice(switches);
    parse(&args, false).unwrap().unwrap().0
}

#[test]
fn constructor_dispatch_observes_owned_and_borrowed_names_and_only_explicit_exports() {
    let bulk = options(&["--pie", "--export-all", "--export-dynamic", "--entry=λ"]);
    assert!(bulk.command_dtors(false));
    assert!(!bulk.command_dtors(true));
    assert!(!options(&["--entry=__wasm_call_ctors"]).command_dtors(false));
    for switch in ["--export", "--export-if-defined", "--undefined"] {
        let mut argv = vec!["--no-entry", "--export", "δ", "--export-all"];
        for _ in 0..40 {
            argv.extend([switch, "__wasm_call_ctors_"]);
        }
        assert!(options(&argv).command_dtors(false));
        argv.extend([switch, "__wasm_call_ctors"]);
        assert!(!options(&argv).command_dtors(false));
    }
    let mut borrowed = options(&["--no-entry"]);
    borrowed.module.entry = Some("__wasm_call_ctors".into());
    assert!(!borrowed.command_dtors(false));
}

#[test]
fn custom_exclusions_and_keep_sets_are_byte_exact() {
    let opts = options(&[
        "--strip-all",
        "--strip-debug",
        "--compress-relocations",
        "--keep-section=δ",
        "--keep-section=name",
        "--keep-section=.debug_",
    ]);
    for label in ["name", "δ", ".debug_"] {
        assert!(opts.keep_metadata(label));
    }
    for label in ["", "Δ", "δx", "producers", ".debug_long"] {
        assert!(!opts.keep_metadata(label));
    }
    for label in [".debug_", ".debug_long_name_λ", ".llvmbc", ".llvmcmd"] {
        assert!(!opts.keep_custom(label));
    }
    for label in ["", ".debug", ".llvmbc.extra", ".llvmcmdλ", "metadata"] {
        assert!(opts.keep_custom(label));
    }
    let keep = options(&[]);
    assert!(keep.keep_custom(".debug_"));
    assert!(!keep.keep_custom(".llvmbc"));
    assert!(keep.keep_metadata("δ"));
}

#[test]
fn runtime_slots_match_parser_modes_and_startup_uses_only_the_ordinary_mutable_tls_base() {
    for (mode, pic) in [
        (&[][..], false),
        (&["--shared"][..], true),
        (&["--pie"][..], true),
        (&["-r"][..], false),
        (&["--shared", "-r"][..], true),
    ] {
        for (thread, shared, cooperative) in [
            (&[][..], false, false),
            (&["--shared-memory"][..], true, false),
            (&["--cooperative-threading"][..], false, true),
        ] {
            let args = [mode, thread].concat();
            let result = parse(&[&["input.o", "-o", "out.wasm"][..], &args].concat(), false);
            if shared && mode.contains(&"-r") {
                assert!(result.is_err());
                continue;
            }
            let opts = result.unwrap().unwrap().0;
            let names = [
                "__wasm_call_ctors",
                if cooperative { "__init_stack_pointer" } else { "__stack_pointer" },
                if cooperative { "__init_tls_base" } else { "__tls_base" },
                "__tls_size",
                "__tls_align",
                "__wasm_init_tls",
            ];
            for (i, sym) in AbiSymbol::ALL.into_iter().enumerate() {
                assert_eq!(sym.bit(), 1 << i);
                assert_eq!(sym.name(&opts), names[i]);
                assert_eq!(
                    sym.present(&opts),
                    match i {
                        0 => true,
                        1 => !pic,
                        _ => shared || cooperative,
                    }
                );
            }
            let mut globals = vec![(SyntheticGlobal::InitTlsBase, true), (SyntheticGlobal::TlsBase, false)];
            assert!(!opts.startup_tls_base(&globals));
            globals.push((SyntheticGlobal::TlsBase, true));
            assert_eq!(opts.startup_tls_base(&globals), pic && !shared);
        }
    }
}

#[test]
fn finalizer_resolves_overrides_after_installing_the_mode() {
    for (mode, partial, shared) in [
        (&[][..], false, false),
        (&["--shared"][..], false, true),
        (&["--shared", "-r"][..], true, true),
        (&["-r"][..], true, false),
    ] {
        let base = options(mode);
        assert_eq!(base.module.merge_data_segments, !partial);
        assert_eq!(base.export_dynamic, shared && !partial);
        let yes = options(&[mode, &["--merge-data-segments", "--export-dynamic"]].concat());
        assert!(yes.module.merge_data_segments && yes.export_dynamic);
        let no = options(&[mode, &["--no-merge-data-segments", "--no-export-dynamic"]].concat());
        assert!(!no.module.merge_data_segments && !no.export_dynamic);
    }
}
