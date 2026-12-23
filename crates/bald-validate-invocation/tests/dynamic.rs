#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_archive::Error;
use bald_validate_invocation::{GccPlugin, Invocation, capture, select_dynamic, select_static};
use std::ffi::OsString;
use std::fs;
use std::path::Path;
use std::process::Command;

fn run(dir: &Path, command: &str, args: &[&str]) {
    let output = Command::new(command).args(args).current_dir(dir).output().unwrap();
    assert!(output.status.success(), "{command} {args:?} {output:?}");
}

fn fixture(dir: &Path) {
    for (name, source) in [
        ("start.o", ".globl _start\n_start: call hello\ncall from_archive\nret\n"),
        ("selected.o", ".globl from_archive\nfrom_archive: ret\n"),
        ("unused.o", ".globl unnecessary\nunnecessary: ret\n"),
        ("provider.o", ".globl hello\nhello: ret\n"),
        ("consumer.o", ".globl f\nf: call unnecessary@PLT\nret\n"),
    ] {
        fs::write(dir.join("source.s"), source).unwrap();
        run(dir, "as", &["--64", "-o", name, "source.s"]);
    }
    run(dir, "ar", &["crsT", "thin.a", "selected.o"]);
    run(dir, "ar", &["crs", "libunused.a", "unused.o"]);
    run(dir, "ar", &["crs", "libhello.a", "provider.o"]);
    run(dir, "ld.bfd", &["-shared", "-o", "libhello.so.1", "provider.o"]);
    run(dir, "ld.bfd", &["-shared", "-o", "libconsumer.so.1", "consumer.o"]);
    fs::write(dir.join("libhello.so"), "GROUP ( libhello.so.1 -lunused )").unwrap();
}

fn link(dir: &Path, words: &str) -> Invocation {
    let args: Vec<OsString> = words.split_whitespace().map(OsString::from).collect();
    capture(dir, &args).unwrap()
}

#[test]
fn standalone_library_checks_demands_even_in_unselected_members() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir);
    fs::write(
        dir.join("alias.s"),
        ".globl impl\n.type impl,@function\nimpl: ret\n.size impl,.-impl\n.symver impl,hello@@V\n",
    )
    .unwrap();
    run(dir, "as", &["--64", "-o", "alias.o", "alias.s"]);
    run(dir, "ar", &["crs", "versioned.a", "alias.o"]);
    for driver in ["ld.bfd", "ld.lld"] {
        let select = |args: &str| {
            let cmd = link(dir, &format!("{driver} -shared -soname libtest.so {args}"));
            bald_validate_invocation::select_with_origins(&cmd)
                .map(|s| s.owners.iter().map(|o| o.position).collect::<Vec<_>>())
        };
        assert_eq!(select("consumer.o libunused.a versioned.a").unwrap(), [0, 1]);
        let Err(Error::Unsupported(reason)) = select("start.o versioned.a libhello.a thin.a") else {
            panic!("versioned alias could change archive selection")
        };
        assert!(reason.contains("versioned export"), "{reason}");
    }
}

#[test]
fn shared_library_selection_has_no_implicit_start_symbol() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir);
    run(dir, "ar", &["crs", "libstart.a", "start.o"]);
    for driver in ["ld.bfd", "ld.lld"] {
        let cmd = link(dir, &format!("{driver} unused.o libstart.a thin.a libhello.so.1"));
        assert_eq!(select_dynamic(&cmd).unwrap().objects.len(), 3);
        let cmd = link(dir, &format!("{driver} -shared -soname libnew.so unused.o libstart.a thin.a libhello.so.1"));
        assert_eq!(select_dynamic(&cmd).unwrap().objects, [cmd.inputs[0].bytes.as_ref()]);
    }
}

#[test]
fn keep_all_script_occurrences_and_apply_archive_state() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    for driver in ["ld.bfd", "ld.lld"] {
        let cmd = link(
            dir,
            &format!(
                "{driver} --no-incremental -L. start.o thin.a --push-state --as-needed -lhello --pop-state -lhello"
            ),
        );
        assert_eq!(cmd.scripts.len(), 2);
        assert!(select_static(&cmd).is_err());
        let selected = select_dynamic(&cmd).unwrap();
        assert_eq!(selected.objects, [cmd.inputs[0].bytes.as_ref(), cmd.inputs[1].thin[0].as_ref()]);
        assert_eq!(selected.dsos, [&cmd.inputs[2], &cmd.inputs[4]]);
        assert!(selected.dsos[0].state.as_needed && !selected.dsos[1].state.as_needed);
        assert!(selected.dsos[0].path.ends_with("libhello.so.1"));
        assert_ne!(selected.dsos[0].group, selected.dsos[1].group);

        let cmd =
            link(dir, &format!("{driver} start.o thin.a --whole-archive libunused.a --no-whole-archive libhello.so.1"));
        let selected = select_dynamic(&cmd).unwrap();
        assert_eq!(selected.objects.len(), 3);
        assert_eq!(selected.objects[2], fs::read(dir.join("unused.o")).unwrap());
    }
}

#[test]
fn reject_ambiguous_interactions_and_unchecked_archive_members() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    for (args, reason) in [
        ("start.o thin.a libconsumer.so.1 libunused.a", "DSO reference"),
        ("start.o thin.a libhello.a libhello.so.1", "competes with a shared definition"),
        ("--as-needed libhello.so.1 start.o thin.a", "nonisolated input"),
        ("start.o thin.a -Bstatic libhello.so.1", "static search mode"),
        ("start.o thin.a", "no explicit shared library"),
    ] {
        let cmd = link(dir, &format!("ld.bfd {args}"));
        let Err(Error::Unsupported(message)) = select_dynamic(&cmd) else { panic!("accepted {args}") };
        assert!(message.contains(reason), "{args}: {message}");
    }
    fs::write(dir.join("not-elf"), "not ELF").unwrap();
    run(dir, "ar", &["q", "libunused.a", "not-elf"]);
    let cmd = link(dir, "ld.bfd start.o thin.a libhello.so.1 libunused.a");
    assert!(matches!(select_dynamic(&cmd), Err(Error::Unsupported(_))));
}

#[test]
fn gcc_plugin_requires_every_archive_member_to_be_native() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    fs::write(dir.join("plugin.s"), ".globl cold\ncold: ret\n.section .gnu.lto_test,\"e\"\n.byte 1\n").unwrap();
    run(dir, "as", &["--64", "-o", "plugin.o", "plugin.s"]);
    run(dir, "ar", &["crs", "libunused.a", "plugin.o"]);
    let mut cmd = link(dir, "ld.bfd start.o thin.a libhello.so.1 libunused.a");
    assert_eq!(select_dynamic(&cmd).unwrap().objects.len(), 2);
    cmd.gcc_plugin = Some(GccPlugin { plugin: Default::default(), wrapper: Default::default() });
    let Err(Error::Unsupported(message)) = select_dynamic(&cmd) else { panic!("skipped an unselected LTO member") };
    assert!(message.contains("native-only"), "{message}");
}

#[test]
fn private_archive_winners_precede_dsos_and_only_exact_versions_discharge_references() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir);
    fs::write(dir.join("private.s"), ".globl hello\n.hidden hello\nhello: ret\n").unwrap();
    run(dir, "as", &["--64", "-o", "private.o", "private.s"]);
    run(dir, "ar", &["crs", "private.a", "private.o"]);
    let cmd = link(dir, "ld.bfd start.o thin.a private.a libhello.so.1");
    assert_eq!(select_dynamic(&cmd).unwrap().objects[2], fs::read(dir.join("private.o")).unwrap());
    // An unversioned static member cannot be selected in place of
    // unnecessary@ONLY_1 from libowner.so.1.
    fs::write(dir.join("owner.map"), "ONLY_1 { global: unnecessary; };").unwrap();
    for soname in ["libowner.so.1", "libother.so.1"] {
        run(dir, "ld.bfd", &["-shared", "--version-script=owner.map", "-soname", soname, "-o", soname, "unused.o"]);
    }
    run(dir, "ld.bfd", &["-shared", "-o", "needs.so", "consumer.o", "libowner.so.1"]);
    let cmd = link(dir, "ld.bfd start.o thin.a needs.so libowner.so.1 libunused.a");
    assert_eq!(select_dynamic(&cmd).unwrap().objects.len(), 2);
    for tail in [
        "libunused.a",
        "libother.so.1 libunused.a",
        "libunused.a libowner.so.1",
        "libowner.so.1 libconsumer.so.1 libunused.a",
    ] {
        let cmd = link(dir, &format!("ld.bfd start.o thin.a needs.so {tail}"));
        assert!(matches!(select_dynamic(&cmd),Err(Error::Unsupported(s)) if s.contains("DSO reference")), "{tail}");
    }
}

#[test]
fn public_function_pulled_before_a_shared_provider_must_be_checked_as_an_export() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir);
    fs::write(dir.join("function.s"), ".globl hello\n.type hello,@function\nhello: ret\n.size hello,.-hello\n")
        .unwrap();
    run(dir, "as", &["--64", "-o", "function.o", "function.s"]);
    run(dir, "ar", &["crs", "function.a", "function.o"]);
    let cmd = link(dir, "ld.bfd start.o thin.a function.a libhello.so.1");
    assert_eq!(select_dynamic(&cmd).unwrap().objects[2], fs::read(dir.join("function.o")).unwrap());
    let reversed = link(dir, "ld.bfd start.o thin.a libhello.so.1 function.a");
    assert!(matches!(select_dynamic(&reversed),Err(Error::Unsupported(s)) if s.contains("nonisolated")));
}

#[test]
fn an_unconditional_first_provider_cannot_affect_archive_pulls() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir);
    let prefix = "ld.lld --incremental -pie -dynamic-linker=/ld.so";
    let cmd = link(dir, &format!("{prefix} libhello.so.1 start.o thin.a"));
    assert_eq!(cmd.interpreter.as_deref(), Some("/ld.so"));
    assert_eq!(select_dynamic(&cmd).unwrap().objects, [cmd.inputs[1].bytes.as_ref(), cmd.inputs[2].thin[0].as_ref()]);
    for (tail, reason) in [
        ("--as-needed libhello.so.1 start.o thin.a", "nonisolated input"),
        ("libconsumer.so.1 start.o thin.a", "missing leading provider"),
        ("libhello.so.1 start.o thin.a libconsumer.so.1", "missing leading provider"),
        // Even unused archive definitions must be disjoint.
        ("libhello.so.1 unused.o libhello.a", "competes with leading provider"),
    ] {
        let cmd = link(dir, &format!("{prefix} {tail}"));
        let Err(Error::Unsupported(message)) = select_dynamic(&cmd) else { panic!("accepted {tail}") };
        assert!(message.contains(reason), "{tail}: {message}");
    }
}

#[test]
fn leading_and_interleaved_providers_cannot_change_disjoint_pulls() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir);
    run(dir, "ld.bfd", &["-shared", "-soname", "libowner.so", "-o", "libowner.so", "unused.o"]);
    for driver in ["ld.bfd", "ld.lld"] {
        for args in [
            "libconsumer.so.1 libowner.so libhello.so.1 start.o thin.a",
            "libconsumer.so.1 start.o libhello.so.1 thin.a libowner.so",
            "start.o --as-needed libhello.so.1 --start-group thin.a --end-group",
        ] {
            let cmd = link(dir, &format!("{driver} {args}"));
            let selected = select_dynamic(&cmd).unwrap();
            let observed: Vec<_> =
                selected.dsos.iter().map(|input| input.path.file_name().unwrap().to_str().unwrap()).collect();
            let ordered: Vec<_> = args.split_whitespace().filter(|arg| arg.starts_with("lib")).collect();
            assert_eq!(observed, ordered);
            assert_eq!(selected.owners.len(), 2);
            assert_eq!(selected.owners[1].member.as_ref().unwrap().1, b"selected.o");
        }
        for tail in [
            "libconsumer.so.1 start.o thin.a libunused.a",
            "libconsumer.so.1 libowner.so start.o thin.a libunused.a",
            "libhello.so.1 start.o thin.a --as-needed libowner.so",
        ] {
            assert!(matches!(select_dynamic(&link(dir, &format!("{driver} {tail}"))), Err(Error::Unsupported(_))));
        }
    }
}

#[test]
fn a_nondefault_version_in_an_unused_member_cannot_answer_a_plain_demand() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir);
    let source = ".globl impl\n.type impl,@function\nimpl: ret\n.size impl,.-impl\n.symver impl,hello@V\n";
    fs::write(dir.join("version.s"), source).unwrap();
    run(dir, "as", &["-o", "version.o", "version.s"]);
    run(dir, "ar", &["crs", "old.a", "version.o"]);
    for driver in ["ld.bfd", "ld.lld"] {
        for archives in ["old.a libhello.a", "libhello.a old.a"] {
            let cmd = link(dir, &format!("{driver} -shared -soname demo.so start.o {archives} thin.a"));
            let selected = bald_validate_invocation::select_with_origins(&cmd).unwrap();
            assert_eq!(selected.objects.len(), 3);
            assert!(selected.owners[1].path.ends_with("libhello.a"));
            assert_eq!(selected.owners[1].member.as_ref().unwrap().1, b"provider.o");
        }
    }
}

#[test]
fn shared_lld_archive_pulls_preceding_a_dso_reference_are_settled() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir);
    let cmd = |tail: &str| link(dir, &format!("ld.lld -shared -soname libdemo.so {tail}"));
    // The driver's final entry demand cannot establish an earlier pull.
    let late = link(dir, "ld.lld -e unnecessary libunused.a libconsumer.so.1");
    assert!(matches!(select_dynamic(&late),Err(Error::Unsupported(s)) if s.contains("DSO reference")));
    let regular = cmd("consumer.o libunused.a libconsumer.so.1");
    let selected = select_dynamic(&regular).unwrap();
    assert_eq!(selected.objects[1], fs::read(dir.join("unused.o")).unwrap());
    for tail in [
        "libunused.a libconsumer.so.1",
        "libunused.a libconsumer.so.1 consumer.o",
        "consumer.o libconsumer.so.1 libunused.a",
    ] {
        assert!(
            matches!(select_dynamic(&cmd(tail)),Err(Error::Unsupported(s)) if s.contains("DSO reference")),
            "{tail}"
        );
    }
}

#[test]
fn hidden_fallback_in_late_archive_only_conflicts_with_default_version() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    fs::write(dir.join("fallback.s"), ".weak hello\n.hidden hello\nhello: ret\n").unwrap();
    run(dir, "as", &["--64", "-o", "fallback.o", "fallback.s"]);
    run(dir, "ar", &["crs", "late.a", "fallback.o"]);
    fs::write(dir.join("versions"), "V { global: hello; local: *; };").unwrap();
    for suffix in ["@V", "@@V"] {
        fs::write(
            dir.join("vers.s"),
            format!(".globl impl\n.type impl,@function\nimpl: ret\n.symver impl,hello{suffix}\n"),
        )
        .unwrap();
        run(dir, "as", &["--64", "-o", "vers.o", "vers.s"]);
        run(dir, "ld.bfd", &["-shared", "--version-script=versions", "-o", "vers.so", "vers.o"]);
        let cmd = link(dir, "ld.lld start.o thin.a vers.so late.a");
        let selected = select_dynamic(&cmd);
        if suffix == "@V" {
            assert_eq!(selected.unwrap().objects.len(), 3);
        } else {
            assert!(matches!(selected, Err(Error::Unsupported(s)) if s.contains("nonisolated")));
        }
    }
}

#[test]
fn lld_extracts_hidden_archive_functions_for_strong_unversioned_dso_demands() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    let provider = ".globl helper\n.type helper,@function\nhelper: ret\n.size helper,.-helper\n";
    fs::write(dir.join("public.s"), provider).unwrap();
    fs::write(dir.join("hidden.s"), format!(".hidden helper\n{provider}")).unwrap();
    run(dir, "as", &["--64", "-o", "public.o", "public.s"]);
    run(dir, "as", &["--64", "-o", "hidden.o", "hidden.s"]);
    run(dir, "ld.bfd", &["-shared", "-soname", "external.so", "-o", "external.so", "public.o"]);
    run(dir, "ar", &["crs", "hidden.a", "hidden.o"]);
    for binding in [".globl", ".weak"] {
        let source = format!("{binding} helper\n.type helper,@function\n.globl use\nuse: call helper@PLT\nret\n");
        fs::write(dir.join("use.s"), source).unwrap();
        run(dir, "as", &["--64", "-o", "use.o", "use.s"]);
        run(dir, "ld.bfd", &["-shared", "-soname", "use.so", "-o", "use.so", "use.o", "external.so"]);
        let cmd = link(dir, "ld.lld --as-needed start.o thin.a hidden.a use.so");
        if binding == ".globl" {
            let selected = select_dynamic(&cmd).unwrap();
            assert_eq!(selected.objects.len(), 3);
            assert_eq!(selected.objects[2], fs::read(dir.join("hidden.o")).unwrap());
            assert_eq!(selected.owners[2].position, 2);
        } else {
            assert!(matches!(select_dynamic(&cmd), Err(Error::Unsupported(s)) if s.contains("DSO reference")));
        }
        for bad in [
            "ld.lld start.o thin.a use.so hidden.a",
            "ld.lld start.o thin.a hidden.a use.so external.so",
            "ld.bfd start.o thin.a hidden.a use.so",
        ] {
            assert!(matches!(select_dynamic(&link(dir, bad)), Err(Error::Unsupported(_))), "{bad}");
        }
    }
}

#[test]
fn lld_qualified_dso_references_do_not_pull_an_unqualified_archive_member() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    fs::write(dir.join("versions"), "V { global: unnecessary; };").unwrap();
    run(dir, "ld.bfd", &["-shared", "--version-script=versions", "-soname", "owner.so", "-o", "owner.so", "unused.o"]);
    run(dir, "ld.bfd", &["-shared", "-o", "needs.so", "consumer.o", "owner.so"]);
    for tail in ["needs.so libunused.a", "libunused.a needs.so"] {
        let cmd = link(dir, &format!("ld.lld start.o thin.a {tail}"));
        let selected = select_dynamic(&cmd).unwrap();
        assert_eq!(selected.objects.len(), 2);
    }
    let cmd = link(dir, "ld.lld start.o thin.a consumer.o needs.so libunused.a");
    assert_eq!(select_dynamic(&cmd).unwrap().objects.len(), 4);
}

#[test]
fn late_lld_member_may_refer_to_an_already_selected_definition() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    fs::write(dir.join("late.s"), ".globl from_archive\nfrom_archive: call hello\nret\n").unwrap();
    run(dir, "as", &["--64", "-o", "late.o", "late.s"]);
    run(dir, "ar", &["crs", "late.a", "late.o"]);
    let cmd = link(dir, "ld.lld start.o provider.o libhello.so.1 late.a");
    let selected = select_dynamic(&cmd).unwrap();
    assert_eq!(selected.objects.len(), 3);
    assert_eq!(selected.objects[2], fs::read(dir.join("late.o")).unwrap());
    // An unrelated earlier DSO cannot affect a pull already settled by
    // the time the first provider of this name appears.
    fs::write(dir.join("function.s"), ".globl hello\n.type hello,@function\nhello: ret\n.size hello,.-hello\n")
        .unwrap();
    run(dir, "as", &["--64", "-o", "function.o", "function.s"]);
    run(dir, "ar", &["crs", "function.a", "function.o"]);
    let early = link(dir, "ld.lld start.o libconsumer.so.1 function.a libhello.so.1 late.a");
    let selected = select_dynamic(&early).unwrap();
    assert_eq!(selected.objects.len(), 3);
    assert_eq!(selected.owners[1].position, 2);
    let ambiguous = link(dir, "ld.lld start.o libhello.so.1 late.a libhello.a");
    assert!(matches!(select_dynamic(&ambiguous), Err(Error::Unsupported(_))));
}

#[test]
fn lld_archive_overlap_after_a_provider_requires_an_independent_demand() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    fs::write(dir.join("late.s"), ".globl hello,from_archive\n.hidden hello\nhello: ret\nfrom_archive: ret\n").unwrap();
    run(dir, "as", &["--64", "-o", "late.o", "late.s"]);
    run(dir, "ar", &["crs", "late.a", "late.o"]);
    let cmd = link(dir, "ld.lld --wrap=unused start.o libhello.so.1 late.a");
    assert_eq!(select_dynamic(&cmd).unwrap().objects.len(), 2);
    fs::write(dir.join("only.s"), ".globl _start\n_start: call hello\nret\n").unwrap();
    run(dir, "as", &["--64", "-o", "only.o", "only.s"]);
    let cmd = link(dir, "ld.lld --wrap=unused only.o libhello.so.1 late.a");
    assert!(matches!(select_dynamic(&cmd),Err(Error::Unsupported(s)) if s.contains("nonisolated")));
}

#[test]
fn lld_default_dynamic_function_precedes_later_weak_lazy_fallbacks() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir);
    let function = ".weak hello\n.type hello,@function\nhello: ret\n.size hello,.-hello\n";
    fs::write(dir.join("weak.s"), function).unwrap();
    fs::write(dir.join("strong.s"), function.replace(".weak", ".globl")).unwrap();
    fs::write(dir.join("fallback.s"), format!(".hidden hello\n{function}.globl extra\nextra: ret\n")).unwrap();
    fs::write(dir.join("extra.s"), ".globl _start\n_start: call hello\ncall extra\nret\n").unwrap();
    fs::write(dir.join("hidden.s"), ".globl _start\n.hidden hello\n_start: call hello\nret\n").unwrap();
    for name in ["weak", "strong", "fallback", "extra", "hidden"] {
        run(dir, "as", &["--64", "-o", &format!("{name}.o"), &format!("{name}.s")]);
    }
    run(dir, "ld.bfd", &["-shared", "-soname", "weak.so", "-o", "weak.so", "weak.o"]);
    run(dir, "ld.bfd", &["-shared", "-soname", "strong.so", "-o", "strong.so", "strong.o"]);
    run(dir, "ar", &["crs", "fallback.a", "fallback.o"]);
    let select = |tail: &str| {
        let cmd = link(dir, &format!("ld.lld --as-needed {tail}"));
        select_dynamic(&cmd).map(|s| s.objects.len())
    };
    assert_eq!(select("start.o thin.a weak.so fallback.a").unwrap(), 2);
    assert_eq!(select("start.o thin.a strong.so fallback.a").unwrap(), 2);
    assert_eq!(select("start.o thin.a fallback.a weak.so").unwrap(), 3);
    assert_eq!(select("extra.o weak.so fallback.a").unwrap(), 2);
    assert!(matches!(select("hidden.o weak.so fallback.a"), Err(Error::Unsupported(_))));
}

#[test]
fn gnu_unique_archive_object_preempts_a_shared_definition() {
    // GCC emits C++ static data members such as
    // std::numeric_limits<double>::max_digits10 as GNU unique objects, and
    // libstdc++.so defines them too: the regular definition wins.
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    for (name, source) in [
        ("start.o", ".globl _start\n_start: call from_limits\nret\n"),
        (
            "limits.o",
            ".globl from_limits\nfrom_limits: ret\n.data\n.globl limit\n.type limit, @gnu_unique_object\n\
             .size limit, 4\nlimit: .long 17\n",
        ),
        ("shared.o", ".data\n.globl limit\n.type limit, @object\n.size limit, 4\nlimit: .long 17\n"),
    ] {
        fs::write(dir.join("source.s"), source).unwrap();
        run(dir, "as", &["--64", "-o", name, "source.s"]);
    }
    run(dir, "ar", &["crs", "liblimits.a", "limits.o"]);
    run(dir, "ld.bfd", &["-shared", "-o", "liblimits.so.1", "shared.o"]);
    for driver in ["ld.bfd", "ld.lld"] {
        let cmd = link(dir, &format!("{driver} start.o liblimits.a liblimits.so.1"));
        let selected = select_dynamic(&cmd).unwrap();
        assert_eq!(
            selected.objects,
            [cmd.inputs[0].bytes.as_ref(), fs::read(dir.join("limits.o")).unwrap().as_slice()]
        );
    }
}
