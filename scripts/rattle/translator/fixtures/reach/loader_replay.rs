use bald_error_core::ErrorKind;
use bald_response::Arguments;
use std::ffi::OsString;
use std::io::Write;
use std::os::unix::ffi::{OsStrExt, OsStringExt};

fn main() {
    let mut args = std::env::args().skip(1);
    let program = match args.next().unwrap().as_str() {
        "none" => None,
        "bytes" => Some(OsString::from_vec(b"LiNk.ExE\xff".to_vec())),
        _ => panic!(),
    };
    let mut command = Vec::new();
    for arg in args {
        command.extend_from_slice(arg.as_bytes());
        command.push(0);
    }
    let arguments = Arguments::from_expanded(program, command).unwrap();
    assert!(!bald_loader_host::replayed());
    // SAFETY: the test harness passes only a private inherited descriptor
    // with no Rust owner, a closed number or an option rejected before use.
    let result = unsafe { bald_loader_host::replay(arguments) };
    let replayed = bald_loader_host::replayed();
    let mut out = Vec::new();
    match result {
        Ok(restored) => {
            out.push(if replayed { 1 } else { 0 });
            if let Some(name) = restored.program() {
                out.extend_from_slice(name.as_bytes());
            }
            out.push(0);
            for token in restored.iter() {
                out.extend_from_slice(token.as_bytes());
                out.push(0);
            }
        }
        Err(error) => {
            assert!(!replayed);
            out.push(match error.kind() {
                ErrorKind::InvalidInvocation => 2,
                ErrorKind::Environment => 3,
                _ => panic!(),
            });
        }
    }
    std::io::stdout().write_all(&out).unwrap();
}
