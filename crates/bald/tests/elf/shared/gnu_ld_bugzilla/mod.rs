//! Reproducers from GNU ld's bug tracker (sourceware.org/bugzilla, product
//! binutils, component ld), run against Bald to check that it does not
//! share the bug. Each test names its PR (`pr_NNNNN_...`). Bugs whose
//! upstream testcase is already in Bald's GNU ld testsuite gate
//! (scripts/expectations/gnu-ld-testsuite) are not repeated here.
//!
//! Where GNU ld's fixed behaviour and LLD's differ, the GNU personality
//! (`ld.bfd`) is checked; tests assert what is correct rather than a
//! reference linker's incidental output.
//!
//! A test marked `#[ignore = "Bald has this bug ..."]` reproduces a bug Bald
//! still shares; run them with `--ignored`, and drop the attribute once the
//! bug is fixed.

use super::*;
use bald_test_support_drivers::write_fixture;

/// Bald under its GNU ld personality, `--no-fork`.
fn gnu() -> Command {
    let mut command = Command::new(bald_bfd_executable());
    command.arg("--no-fork");
    command
}

/// Is `tool --version` runnable? Prints a visible "skipping:" when not.
fn have(tools: &[&str]) -> bool {
    for tool in tools {
        if !Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success()) {
            eprintln!("skipping: {tool} is not available");
            return false;
        }
    }
    true
}

fn fixture(tools: &[&str]) -> Option<TestDir> {
    have(tools).then(TestDir::new)
}

fn x86_64_fixture(tools: &[&str]) -> Option<TestDir> {
    (elf_x86_64_host() && have(tools)).then(TestDir::new)
}

/// Write `source` to `name` and assemble or compile it with `tool <flags> -c`
/// (`gcc`, `cc`, `clang`, `aarch64-linux-gnu-gcc`, ...).
fn cc(t: &TestDir, tool: &str, flags: &[&str], name: &str, source: &str) -> PathBuf {
    compile_with(t, tool, flags, name, source)
}

/// Write `source` to `name` and assemble it with a GNU `as` (`as`,
/// `aarch64-linux-gnu-as`, ...).
fn gas(t: &TestDir, tool: &str, flags: &[&str], name: &str, source: &str) -> PathBuf {
    let src = write_fixture(t.path(name), source);
    let object = src.with_extension("o");
    checked(Command::new(tool).args(flags).arg(&src).arg("-o").arg(&object));
    object
}

/// Run `command <args> <inputs> -o <out>`; the caller checks the result.
fn link_with(mut command: Command, args: &[&str], inputs: &[&Path], out: &Path) -> Output {
    command.args(args).args(inputs).arg("-o").arg(out).output().unwrap()
}

/// [`link_with`] through [`gnu`].
fn ld(args: &[&str], inputs: &[&Path], out: &Path) -> Output {
    link_with(gnu(), args, inputs, out)
}

/// The link failed with an ordinary diagnostic (exit 1, no panic); returns
/// stderr.
#[track_caller]
fn rejected(out: &Output) -> String {
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
    stderr
}

/// The link did not crash: it succeeded or failed with an ordinary
/// diagnostic. Returns stderr.
#[track_caller]
fn no_crash(out: &Output) -> String {
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(matches!(out.status.code(), Some(0 | 1)), "{:?}: {stderr}", out.status);
    assert!(!stderr.contains("panicked"), "{stderr}");
    stderr
}

/// A compiler driver (`gcc`, `g++`, `aarch64-linux-gnu-gcc`, ...) that
/// links with Bald's GNU personality.
fn driver(t: &TestDir, compiler: &str) -> Command {
    let mut command = Command::new(compiler);
    command.arg(format!("-B{}", bald_as_ld(t).display())).arg("-fuse-ld=bfd").current_dir(t.dir.path());
    bald_as(bald_as_ld(t).as_path(), "ld.bfd");
    command
}

/// Link like `<compiler> <args> -o <out>` with a MinGW gcc, but through
/// Bald: MinGW's collect2 ignores `-B` and always runs the system `ld`, so
/// take the linker command line from `-###` and hand it to Bald. `args` must
/// name objects, not sources (`-###` compiles nothing).
fn mingw_link(t: &TestDir, compiler: &str, args: &[&str], out: &Path) -> Output {
    let plan = Command::new(compiler).args(args).arg("-o").arg(out).arg("-###").current_dir(t.dir.path()).output();
    let plan = plan.unwrap();
    let stderr = String::from_utf8_lossy(&plan.stderr);
    let line = stderr.lines().find(|line| line.contains("collect2")).unwrap_or_else(|| panic!("{stderr}"));
    let mut words = line.split_whitespace().map(|word| word.trim_matches('"')).skip(1);
    let mut ld_args = Vec::new();
    while let Some(word) = words.next() {
        if word == "-plugin" {
            words.next();
        } else if !word.starts_with("-plugin-opt") && !word.starts_with("-fuse-ld") {
            ld_args.push(word);
        }
    }
    gnu().args(ld_args).current_dir(t.dir.path()).output().unwrap()
}

fn tool_stdout(tool: &str, args: &[&str], file: &Path) -> String {
    let out = Command::new(tool).args(args).arg(file).output().unwrap();
    assert!(out.status.success(), "{tool} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// `objdump <args> <file>` (host objdump reads every ELF target).
fn objdump(args: &[&str], file: &Path) -> String {
    tool_stdout("objdump", args, file)
}

/// `nm <args> <file>`.
fn nm(args: &[&str], file: &Path) -> String {
    tool_stdout("nm", args, file)
}

/// Run `exe` under `qemu` (`qemu-aarch64-static`, ...) with `-L sysroot`.
fn qemu_run(qemu: &str, sysroot: &str, exe: &Path) -> Output {
    Command::new(qemu).args(["-L", sysroot]).arg(exe).output().unwrap()
}

mod b01;
mod b02;
mod b03;
mod b04;
mod b05;
mod b06;
mod b07;
mod b08;
mod b09;
mod b10;
mod b11;
mod b12;
mod b13;
mod b14;
mod b15;
mod b16;
mod b17;
mod b18;
mod b19;
mod b20;
mod b21;
mod b22;
mod b23;
mod b24;
mod b25;
mod b26;
mod b27;
mod b28;
mod b29;
mod b30;
mod b31;
mod b32;
mod b33;
mod b34;
mod b35;
mod b36;
mod b37;
mod b38;
mod b39;
mod b40;
mod b41;
mod b42;
mod b43;
mod b44;
mod b45;
mod b46;
mod b47;
mod b48;
mod b49;
mod b50;
mod b51;
mod b52;
