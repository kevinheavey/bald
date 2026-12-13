use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

pub fn run(dir: &Path, cmd: &mut Command) {
    let result = cmd.current_dir(dir).output().unwrap();
    assert!(result.status.success(), "{cmd:?} {result:?}");
}

pub fn assemble(dir: &Path, name: &str, source: &str) -> Vec<u8> {
    fs::write(dir.join("input.s"), source).unwrap();
    run(dir, Command::new("as").args(["--64", "-o", name, "input.s"]));
    fs::read(dir.join(name)).unwrap()
}

pub fn link(dir: &Path, names: &[&str], gc: bool, stripped: bool) -> Vec<u8> {
    let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut bald = Command::new(fs::canonicalize(path).unwrap());
        // Match GNU positional archive semantics even when the binary is named bald-elf.
        bald.arg0("ld.bfd").args(["--no-fork", "--threads=1", "--no-incremental"]);
        bald
    } else {
        Command::new("ld.bfd")
    };
    ld.args(["--build-id=none", "-static", "-z", "separate-code", "-e", "_start", "-o", "out"]);
    ld.arg(if gc { "--gc-sections" } else { "--no-gc-sections" });
    if stripped {
        ld.arg("-s");
    }
    run(dir, ld.args(names));
    fs::read(dir.join("out")).unwrap()
}
