use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use std::ffi::OsStr;
use std::ops::ControlFlow;
use std::path::Path;

#[test]
fn trace_options_use_one_default_and_the_last_destination() {
    for (program, target) in [
        ("bald", vec![]),
        ("ld", vec![]),
        ("ld.lld", vec![]),
        ("lld-link", vec![]),
        ("ld64.lld", vec!["-arch", "x86_64"]),
        ("ld.lld", vec!["-m", "i386pep"]),
        ("x86_64-w64-mingw32-ld", vec![]),
    ] {
        for (flags, expected) in [
            (vec!["--time-trace"], "image.out.time-trace.json"),
            (vec!["--time-trace="], "image.out.time-trace.json"),
            (vec!["--time-trace=first.json", "--time-trace"], "image.out.time-trace.json"),
            (vec!["--time-trace=first.json", "--time-trace="], "image.out.time-trace.json"),
            (vec!["--time-trace", "--time-trace=chosen.json"], "chosen.json"),
            (vec!["--time-trace=first.json", "--time-trace=chosen.json"], "chosen.json"),
        ] {
            let output: &[&str] = if program == "lld-link" { &["/out:image.out"] } else { &["-o", "image.out"] };
            let parsed = bald_test_support_par::par(|par| {
                parse_with_diagnostics_and_program(
                    par,
                    &Diagnostics::default(),
                    target
                        .iter()
                        .copied()
                        .chain(flags.iter().copied())
                        .chain(output.iter().copied())
                        .chain(["input.o"]),
                    Some(OsStr::new(program)),
                )
            })
            .unwrap_or_else(|error| panic!("{program} {target:?} {flags:?}: {error}"));
            let ControlFlow::Continue(args) = parsed else { panic!("unexpected print request") };
            assert_eq!(args.common.time_trace.as_deref(), Some(Path::new(expected)), "{program} {flags:?}");
        }
    }
}

#[test]
fn llvm_plugin_trace_aliases_share_the_destination_order() {
    for flags in [
        vec!["--plugin-opt=time-trace="],
        vec!["--time-trace=first.json", "--plugin-opt=time-trace="],
        vec!["--plugin-opt=time-trace=first.json", "--time-trace"],
        vec!["-plugin-opt", "time-trace="],
    ] {
        let ControlFlow::Continue(args) = bald_test_support_par::par(|par| {
            parse_with_diagnostics_and_program(
                par,
                &Diagnostics::default(),
                flags.iter().copied().chain(["-o", "image.out", "input.o"]),
                Some(OsStr::new("ld.lld")),
            )
        })
        .unwrap() else {
            panic!("unexpected print request")
        };
        assert_eq!(args.common.time_trace.as_deref(), Some(Path::new("image.out.time-trace.json")), "{flags:?}");
    }
}

#[test]
fn derived_trace_and_debug_names_use_the_last_request_and_final_image() {
    for output in ["-", "./-", "dir/image.bin"] {
        for debug in ["--separate-debug-file", "--separate-debug-file="] {
            let ControlFlow::Continue(args) = bald_test_support_par::par(|par| {
                parse_with_diagnostics_and_program(
                    par,
                    &Diagnostics::default(),
                    [
                        "--time-trace=named",
                        "--separate-debug-file=named.dbg",
                        "-o",
                        output,
                        debug,
                        "--time-trace",
                        "input.o",
                    ]
                    .into_iter(),
                    Some(OsStr::new("ld.lld")),
                )
            })
            .unwrap() else {
                panic!("unexpected print request")
            };
            let trace_base = if output == "-" { "out" } else { output };
            assert_eq!(
                args.common.time_trace.unwrap().as_os_str(),
                OsStr::new(&format!("{trace_base}.time-trace.json"))
            );
            assert_eq!(
                args.elf.diagnostics.separate_debug_file.unwrap().as_os_str(),
                OsStr::new(&format!("{output}.dbg"))
            );
        }
    }
}

#[cfg(unix)]
#[test]
fn explicit_and_derived_trace_names_are_rebased_once() {
    for (flag, expected) in [
        ("--time-trace=/traces/t.json", "/root/traces/t.json"),
        ("--time-trace", "/root/images/image.time-trace.json"),
        ("--time-trace=local.json", "local.json"),
    ] {
        let ControlFlow::Continue(args) = bald_test_support_par::par(|par| {
            parse_with_diagnostics_and_program(
                par,
                &Diagnostics::default(),
                [flag, "-o", "/images/image", "in.o", "--chroot", "/root"].into_iter(),
                Some(OsStr::new("ld.lld")),
            )
        })
        .unwrap() else {
            panic!("unexpected print request")
        };
        assert_eq!(args.common.time_trace.as_deref(), Some(Path::new(expected)));
    }
}
