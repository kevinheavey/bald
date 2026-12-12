use bald_wasm_args::parse;
use bald_wasm_options::Options;
use bald_wasm_output_kind::{OutputKind, Threading};
use bald_wasm_unresolved::Action;

fn options(args: &[&str]) -> Options {
    parse(args, false).unwrap().unwrap().0
}

#[test]
fn plain_executable_keeps_the_default_layout_and_diagnostics() {
    let opts = options(&["-o", "out.wasm", "in.o"]);
    let module = opts.module;
    assert_eq!(module.kind, OutputKind::Executable);
    assert_eq!(module.entry.as_deref(), Some("_start"));
    assert!(module.stack_first && module.merge_data_segments);
    assert_eq!((module.stack_size, module.table_base, module.optimize), (65536, 1, 1));
    assert!(module.gc.enabled() && !module.gc.reports());
    assert_eq!(opts.threading, Threading::Single);
    let diagnostics = opts.diagnostics;
    assert_eq!(diagnostics.error_limit, 20);
    assert!(diagnostics.demangle && diagnostics.check_features && diagnostics.check_shared_signatures);
}

#[test]
fn output_kind_follows_r_shared_and_pie() {
    for (flags, kind) in [
        (&[][..], OutputKind::Executable),
        (&["--pie"][..], OutputKind::Pie),
        (&["--pie", "--no-pie"][..], OutputKind::Executable),
        (&["--shared"][..], OutputKind::Shared),
        (&["-r"][..], OutputKind::Relocatable),
        (&["--shared", "-r"][..], OutputKind::RelocatableShared),
    ] {
        let mut args = vec!["-o", "out.wasm", "in.o", "--no-gc-sections"];
        args.extend_from_slice(flags);
        assert_eq!(options(&args).module.kind, kind, "{flags:?}");
    }
    for flags in [["--shared", "--pie"], ["-r", "--pie"]] {
        let mut args = vec!["-o", "out.wasm", "in.o", "--no-gc-sections"];
        args.extend_from_slice(&flags);
        assert!(parse(&args, false).is_err(), "{flags:?}");
    }
}

#[test]
fn threading_and_unresolved_policy_are_one_mode_each() {
    let opts = options(&["-o", "out.wasm", "in.o", "--cooperative-threading"]);
    assert_eq!(opts.threading, Threading::Cooperative);
    assert_eq!(options(&["-o", "out.wasm", "in.o", "--shared-memory"]).threading, Threading::SharedMemory);
    assert!(parse(&["-o", "out.wasm", "in.o", "--shared-memory", "--cooperative-threading"], false).is_err());
    let policy = |flags: &[&str]| {
        let mut args = vec!["-o", "out.wasm", "in.o"];
        args.extend_from_slice(flags);
        options(&args).unresolved.action
    };
    assert_eq!(policy(&[]), Action::Error);
    assert_eq!(policy(&["--unresolved-symbols=import-dynamic"]), Action::ImportDynamic);
    // --allow-undefined wins whatever follows it, as in wasm-ld.
    assert_eq!(policy(&["--allow-undefined", "--unresolved-symbols=import-dynamic"]), Action::Ignore);
}

#[test]
fn empty_arguments_are_skipped_as_wasm_ld_skips_them() {
    let opts = options(&["", "-o", "out.wasm", "", "in.o", ""]);
    let inputs: Vec<_> = opts.inputs.iter().map(|(path, _)| path.to_str().unwrap()).collect();
    assert_eq!(inputs, ["in.o"]);
}

#[test]
fn cancelling_pie_restores_the_defaults_of_the_remaining_kind() {
    for (flags, kind, entry, collect, export) in [
        (&[][..], OutputKind::Executable, Some("_start"), true, false),
        (&["-shared"][..], OutputKind::Shared, Some("__wasm_call_ctors"), true, true),
        (&["-r"][..], OutputKind::Relocatable, None, false, false),
        (&["-relocatable", "--shared"][..], OutputKind::RelocatableShared, None, false, false),
    ] {
        let mut args = vec!["-o", "out.wasm", "in.o", "-pie"];
        args.extend_from_slice(flags);
        args.push("-no-pie");
        let opts = options(&args);
        assert_eq!(opts.module.kind, kind);
        assert_eq!(opts.module.entry.as_deref(), entry);
        assert_eq!(opts.module.gc.enabled(), collect);
        assert_eq!(opts.module.merge_data_segments, collect);
        assert_eq!(opts.export_dynamic, export);
        assert_eq!(opts.memory_interface.imported(), kind.shared());
        assert_eq!(opts.memory_interface.export().is_some(), !kind.shared() && !kind.relocatable());
    }
}

#[test]
fn version_observes_table_configuration_errors() {
    let base = ["-r", "--shared", "--export-table", "--growable-table"];
    let mut args = base.to_vec();
    args.push("--version");
    let error = parse(&args, false).err().unwrap();
    assert_eq!(
        error.to_string(),
        "-shared/-pie is incompatible with --export-table\n\
        --relocatable is incompatible with --export-table\n\
        --relocatable is incompatible with --growable-table"
    );
    assert!(parse(&["--version", "--import-table", "--export-table"], false).unwrap().is_none());
    args.push("--help");
    assert!(parse(&args, false).unwrap().is_none());
}

#[test]
fn shared_memory_export_is_checked_before_version_and_after_help() {
    let flags = ["--shared", "--export-memory=", "--version"];
    assert_eq!(parse(&flags, false).err().unwrap().to_string(), "--export-memory is incompatible with --shared");
    assert!(parse(&["--help", "--shared", "--export-memory="], false).unwrap().is_none());

    let error =
        parse(&["-r", "--shared", "--growable-table", "--export-memory", "--error-limit=1"], false).err().unwrap();
    assert_eq!(
        error.to_string(),
        "--relocatable is incompatible with --growable-table\n\
        too many errors emitted, stopping now (use -error-limit=0 to see all errors)"
    );
}

#[test]
fn named_memory_operands_survive_bare_flags_and_become_owned() {
    let (opts, _) = {
        let source = String::from("--import-memory=,heap,aux");
        let export = String::from("--export-memory=");
        parse(&["-o", "out", "in.o", &source, &export, "--import-memory", "--export-memory"], false).unwrap().unwrap()
    };
    assert_eq!(opts.memory_interface.import(), Some(("", "heap,aux")));
    assert_eq!(opts.memory_interface.export(), Some(""));
}

#[test]
fn version_checks_threading_with_other_configuration_errors() {
    let flags = ["--shared-memory", "--cooperative-threading", "--version"];
    assert_eq!(
        parse(&flags, false).err().unwrap().to_string(),
        "--cooperative-threading is incompatible with --shared-memory"
    );
    assert!(parse(&[&flags[..], &["--help"]].concat(), false).unwrap().is_none());
    assert!(parse(&["-r", "--shared-memory", "--version"], false).unwrap().is_none());

    let errors = parse(
        &[
            "--page-size=x",
            "--shared",
            "--export-memory",
            "--error-limit=3",
            "--shared-memory",
            "--cooperative-threading",
            "--version",
        ],
        false,
    )
    .err()
    .unwrap();
    assert_eq!(
        errors.to_string(),
        "--page-size=x: number expected, but got 'x'\n\
        --page_size=N must be either 1 or 65536\n\
        --export-memory is incompatible with --shared\n\
        too many errors emitted, stopping now (use -error-limit=0 to see all errors)"
    );
}

#[test]
fn relocatable_compression_collects_link_errors_after_version() {
    let base = ["-o", "out", "in.o", "-r", "--compress-relocations"];
    let debug = "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all";
    let partial = "-r -and --compress-relocations may not be used together";
    for (extra, expected) in [
        (&[][..], format!("{debug}\n{partial}")),
        (
            &["--error-limit=1"][..],
            format!("{debug}\ntoo many errors emitted, stopping now (use -error-limit=0 to see all errors)"),
        ),
        (&["--error-limit=2"][..], format!("{debug}\n{partial}")),
        (&["-s", "-S"][..], partial.to_owned()),
    ] {
        let args = [&base[..], extra].concat();
        assert_eq!(parse(&args, false).err().unwrap().to_string(), expected);
    }
    assert!(parse(&[&base[..], &["--version"]].concat(), false).unwrap().is_none());
    let opts = options(&["--thinlto-index-only", "in.o"]);
    assert!(opts.lto_adapter.index_only.enabled());
}
