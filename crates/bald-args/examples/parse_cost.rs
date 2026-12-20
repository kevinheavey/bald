//! Count instructions for 100 public parser calls without opening link inputs.
//! Run as `parse_cost <elf|mingw|coff> <five-option groups> [extra input paths]`.
use std::{ffi::OsStr, hint::black_box};

fn main() {
    let mut config = std::env::args().skip(1);
    let driver = config.next().expect("expected elf, mingw or coff");
    let groups: usize = config.next().expect("expected group count").parse().unwrap();
    let files: usize = config.next().map_or(0, |n| n.parse().unwrap());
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
        _ => panic!("expected elf, mingw or coff"),
    };
    for _ in 0..groups {
        args.extend_from_slice(group);
    }
    let paths: Vec<_> = (0..files).map(|i| format!("build/obj/unit{i}.o")).collect();
    args.extend(paths.iter().map(String::as_str));
    bald_test_support_par::par(|par| {
        for _ in 0..100 {
            let outcome = bald_args::parse_with_diagnostics_and_program(
                par,
                &bald_args_diagnostics::Diagnostics::default(),
                black_box(&args).iter().copied(),
                Some(OsStr::new(program)),
            )
            .unwrap();
            assert!(black_box(outcome).is_continue());
        }
    });
}
