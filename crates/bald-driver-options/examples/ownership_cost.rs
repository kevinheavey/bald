//! Count instructions in startup scans and native option grouping.
use bald_driver_options::{
    Driver, ProgramDriver,
    scan::{Options, is_wasm_invocation, response_options},
};
use std::{ffi::OsStr, hint::black_box};

fn main() {
    let mut config = std::env::args().skip(1);
    let long = config.next().as_deref() == Some("long");
    let personality = config.next().unwrap_or_else(|| "ld.bfd".to_owned());
    let repetitions: usize = config.next().map_or(2000, |s| s.parse().unwrap());
    let mingw = personality == "mingw";
    let name = if mingw { "ld.lld" } else { personality.as_str() };
    let program = Some(OsStr::new(name));
    let driver = ProgramDriver::for_program(program).grammar(mingw || name.contains("mingw32"));
    let mut args = Vec::new();
    if mingw {
        args.extend(["-m", "i386pep"]);
    }
    if driver == Driver::Coff {
        args.extend(["/out:-mi386pep", "/entry:start", "start.obj"]);
    } else {
        args.extend(["-o", "-mi386pep", "start.o"]);
    }
    if long {
        for _ in 0..64 {
            if driver == Driver::Coff {
                args.extend(["/libpath:lib", "/defaultlib:foo", "/out:output", "/nologo", "file.obj"]);
            } else {
                args.extend(["-Llib", "-lfoo", "-o", "--", "file.o"]);
            }
        }
        args.extend(["--rsp-quoting=posix", "more.o", "last.o"]);
    }
    for _ in 0..repetitions {
        let argv = black_box(&args);
        black_box(is_wasm_invocation(argv, program));
        black_box(response_options(argv.iter().copied(), program, Default::default()));
        if name != "wasm-ld" {
            for group in Options::new(argv, driver) {
                black_box(group);
            }
        }
    }
}
