//! Run `parse_cost <elf|mingw|coff|macho> <five-option groups> [extra paths] [timed calls]`.
//! With no timed calls, run 100 parses for instruction counting. Otherwise
//! use those 100 to warm up and print elapsed nanoseconds for the timed calls.
use std::{ffi::OsStr, hint::black_box};

fn main() {
    let mut config = std::env::args().skip(1);
    let driver = config.next().expect("expected elf, mingw, coff or macho");
    let groups: usize = config.next().expect("expected group count").parse().unwrap();
    let files: usize = config.next().map_or(0, |n| n.parse().unwrap());
    let timed = config.next().map(|n| n.parse::<usize>().unwrap());
    assert!(config.next().is_none());
    let (program, mut args, group) = match driver.as_str() {
        "coff" => (
            "lld-link",
            vec!["a.obj", "/entry:f"],
            &["/libpath:foo", "/subsystem:windows", "/threads:2", "/out:q.exe", "/defaultlib:user32.lib"][..],
        ),
        "mingw" => (
            "ld.lld",
            vec!["-m", "i386pep", "a.obj"],
            &["-Lfoo", "--subsystem=windows", "--threads=2", "--file-alignment=512", "-lbar"][..],
        ),
        "elf" => ("ld.lld", vec!["a.o"], &["-Lfoo", "--hash-style=gnu", "--threads=2", "--gc-sections", "-lbar"][..]),
        // What clang passes, with options that a build adds.
        "macho" => (
            "ld64.lld",
            vec![
                "-demangle",
                "-dynamic",
                "-arch",
                "arm64",
                "-platform_version",
                "macos",
                "13.0.0",
                "15.2",
                "-syslibroot",
                "/sdk",
                "-o",
                "app",
                "a.o",
                "-lSystem",
            ],
            &["-Lfoo", "-lbar", "-framework", "Foundation", "-dead_strip"][..],
        ),
        _ => panic!("expected elf, mingw, coff or macho"),
    };
    for _ in 0..groups {
        args.extend_from_slice(group);
    }
    let paths: Vec<_> = (0..files).map(|i| format!("build/obj/unit{i}.o")).collect();
    args.extend(paths.iter().map(String::as_str));
    bald_test_support_par::par(|par| {
        let parse = || {
            let outcome = bald_args::parse_with_diagnostics_and_program(
                par,
                &bald_args_diagnostics::Diagnostics::default(),
                black_box(&args).iter().copied(),
                Some(OsStr::new(program)),
            )
            .unwrap();
            assert!(black_box(outcome).is_continue());
        };
        for _ in 0..100 {
            parse();
        }
        if let Some(calls) = timed {
            let start = std::time::Instant::now();
            for _ in 0..calls {
                parse();
            }
            println!("{}", start.elapsed().as_nanos());
        }
    });
}
