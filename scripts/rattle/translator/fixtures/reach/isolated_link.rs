//! Start this binary again through the linker's actual isolated runner.
//! The child uses Bald's request reader and result writer.
use bald_env::isolated::{self, Request, Target};
use bald_link_api::ProcessLinkOptions;
use std::ffi::OsStr;
use std::num::NonZeroUsize;

fn child(mode: &OsStr) {
    let request = Request::receive().unwrap();
    assert!(request.target == Target::Macho);
    assert_eq!(request.maximum.unwrap().get(), 3);
    assert!(request.program.is_none());
    match mode.to_str().unwrap() {
        "ok" => isolated::complete().unwrap(),
        "diagnostic" => {
            isolated::record("invalid-input", b"bad\n\xff").unwrap();
            std::process::exit(1);
        }
        "panic" => std::process::exit(101),
        "missing" => std::process::exit(29),
        "invalid" => std::fs::write(&request.result, b"bad").unwrap(),
        "conflict" => {
            isolated::complete().unwrap();
            std::process::exit(17);
        }
        _ => panic!("unexpected child mode"),
    }
}

pub fn run() {
    let mut argv = std::env::args_os();
    let _ = argv.next();
    if let Some(header) = argv.next() {
        assert!(header == isolated::HEADER);
        let mode = argv.next().unwrap();
        assert!(argv.next().is_none());
        child(&mode);
        return;
    }
    let options = ProcessLinkOptions::default()
        .with_max_threads(NonZeroUsize::new(3).unwrap())
        .with_isolated_linker(std::env::current_exe().unwrap());
    for mode in ["ok", "diagnostic", "panic", "missing", "invalid", "conflict"] {
        let args = [OsStr::new(mode)];
        let outcome = bald_link_isolate::run_typed(&args, &options, Target::Macho, |_| panic!("in process"));
        if mode == "ok" {
            outcome.unwrap();
            println!("ok");
            continue;
        }
        let error = outcome.unwrap_err();
        println!("{} {}", mode, error.kind().code());
        if mode != "diagnostic" {
            let status = match mode {
                "panic" => "exit status: 101",
                "missing" => "exit status: 29",
                "invalid" => "exit status: 0",
                "conflict" => "exit status: 17",
                _ => unreachable!(),
            };
            let message = error.to_string();
            assert!(message.contains(status));
            assert!(message.contains("without a valid result"));
        }
        assert!(!isolated::active());
    }
}
