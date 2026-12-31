//! Exercise Bald's own Windows SDK tool lookup on a temporary Linux file tree.
use std::process::Command;

pub fn run() {
    let mut args = std::env::args_os();
    let _ = args.next();
    let tool = args.next().unwrap();
    let bytes = args.next().unwrap();
    let failure = args.next().is_some();
    let mut cmd = Command::new(&tool);
    cmd.arg("").arg(&bytes).arg("last");
    if failure {
        let error = bald_pe_msvc_dirs::output(&mut cmd).err().unwrap();
        println!("error {:?} {:?}", error.kind(), error.raw_os_error());
    } else {
        let output = bald_pe_msvc_dirs::output(&mut cmd).unwrap();
        let out = std::str::from_utf8(&output.stdout).unwrap();
        let err = std::str::from_utf8(&output.stderr).unwrap();
        println!("result {} {out} {err}", output.status.success());
    }
}
