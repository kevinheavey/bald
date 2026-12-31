//! One process sends Bald's actual isolated request, another receives it.
//! The receiver checks the wire format as well as the decoded values.
use bald_env::isolated::{self, Request, Target};
use std::num::NonZeroUsize;
use std::path::PathBuf;
use std::process::Command;

pub fn run() {
    let mut args = std::env::args_os();
    let _ = args.next();
    let endpoint = args.next().unwrap();
    let result = PathBuf::from(args.next().unwrap());
    let mode = args.next().unwrap();
    let program = args.next();
    assert!(args.next().is_none());
    let (target, limit, wire) = match mode.to_str().unwrap() {
        "elf" => (Target::Elf, 0, "ld.lld:0"),
        "macho" => (Target::Macho, 1, "ld64.lld:1"),
        "coff" => (Target::Coff, 29, "lld-link:29"),
        "wasm" => (Target::Wasm, usize::MAX, "wasm-ld:18446744073709551615"),
        _ => panic!("unknown format"),
    };
    let maximum = NonZeroUsize::new(limit);
    assert!(!isolated::active());
    if endpoint == isolated::HEADER {
        assert_eq!(std::env::var("BALD_INTERNAL_LINK_REQUEST").unwrap(), wire);
        let received = Request::receive().unwrap();
        assert!(isolated::active());
        assert!(received.target == target);
        assert_eq!(received.maximum, maximum);
        assert_eq!(received.program, program);
        assert_eq!(received.result, result);
        if received.program.is_some() {
            isolated::record("link", b"a\0\xff").unwrap();
        } else {
            isolated::complete().unwrap();
        }
        return;
    }
    let request = Request { target, maximum, program, result };
    let mut cmd = Command::new(&endpoint);
    cmd.env("BALD_INTERNAL_LINK_PROGRAM", "stale");
    request.send(&mut cmd);
    cmd.arg(&request.result).arg(&mode);
    if let Some(name) = &request.program {
        cmd.arg(name);
    }
    let ok = cmd.status().is_ok_and(|status| status.success());
    assert!(ok);
    assert!(!isolated::active());
}
