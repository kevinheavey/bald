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
use bald_test_support_dynamic::driver::compile_with as cc;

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

fn gcc_with(t: &TestDir, flags: &[&str], name: &str, source: &str) -> PathBuf {
    cc(t, "gcc", flags, name, source)
}

/// Write `source` to `name` and assemble it with a GNU `as` (`as`,
/// `aarch64-linux-gnu-as`, ...).
fn gas(t: &TestDir, tool: &str, flags: &[&str], name: &str, source: &str) -> PathBuf {
    let src = t.write(name, source);
    let object = src.with_extension("o");
    checked(Command::new(tool).args(flags).arg(&src).arg("-o").arg(&object));
    object
}

fn native_asm(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "as", &[], name, source)
}

fn asm64(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "as", &["--64"], name, source)
}

fn asm32(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "as", &["--32"], name, source)
}

fn arm_asm(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "arm-linux-gnueabihf-as", &[], name, source)
}

fn aarch64_asm(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "aarch64-linux-gnu-as", &[], name, source)
}

fn mingw64_asm(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "x86_64-w64-mingw32-as", &[], name, source)
}

fn riscv64_asm(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "riscv64-linux-gnu-as", &[], name, source)
}

fn gcc(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gcc_with(t, &[], name, source)
}

fn gcc_o2(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gcc_with(t, &["-O2"], name, source)
}

fn gcc_o2_pic(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gcc_with(t, &["-O2", "-fPIC"], name, source)
}

fn gcc_lto(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gcc_with(t, &["-O2", "-flto"], name, source)
}

fn gcc_pic(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gcc_with(t, &["-fPIC"], name, source)
}

/// Run `command <args> <inputs> -o <out>`; the caller checks the result.
fn link_with(mut command: Command, args: &[&str], inputs: &[&Path], out: &Path) -> Output {
    command.args(args).args(inputs).arg("-o").arg(out).output().unwrap()
}

/// [`link_with`] through [`gnu`].
fn ld(args: &[&str], inputs: &[&Path], out: &Path) -> Output {
    link_with(gnu(), args, inputs, out)
}

/// Link successfully with the GNU driver and return the path for inspection.
#[track_caller]
fn linked(path: PathBuf, args: &[&str], inputs: &[&Path]) -> PathBuf {
    assert_success(&ld(args, inputs, &path));
    path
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

/// The first bracket is the EAT index. Recent objdump also prints the
/// biased ordinal and hint before the name.
fn pe_exports(headers: &str) -> impl Iterator<Item = (u32, &str)> {
    let table = headers.split_once("[Ordinal/Name Pointer] Table").expect("PE export table").1;
    table.lines().skip(1).take_while(|line| !line.trim().is_empty()).filter_map(|line| {
        let (index, rest) = line.trim_start().strip_prefix('[')?.split_once(']')?;
        Some((index.trim().parse().ok()?, rest.split_whitespace().next_back()?))
    })
}

fn run_i386(exe: &Path) -> Output {
    match Command::new(exe).output() {
        Err(error) if error.raw_os_error() == Some(8) => Command::new("qemu-i386").arg(exe).output(),
        result => result,
    }
    .expect("run i386 executable natively or under qemu-i386")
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

/// `compiler <args> -o <out>` linking through Bald inside the temp dir; the
/// link must succeed.
#[track_caller]
fn driver_link(t: &TestDir, compiler: &str, args: &[&str], name: &str) -> PathBuf {
    let out = t.path(name);
    driver(t, compiler).args(args).arg("-o").arg(&out).checked_output();
    out
}

/// Link `inputs` with `compiler` (through Bald) and `args`, asserting success.
#[track_caller]
fn driver_link_inputs(t: &TestDir, compiler: &str, args: &[&str], inputs: &[&Path], name: &str) -> PathBuf {
    let out = t.path(name);
    assert_success(&link_with(driver(t, compiler), args, inputs, &out));
    out
}

/// `<driver> <args...> -o <out>` run inside the test directory.
fn drive(t: &TestDir, compiler: &str, args: &[&str], out: &Path) -> Output {
    link_with(driver(t, compiler), args, &[], out)
}

/// Can `gcc -m32` link a C program through Bald?
fn gcc_m32_available(t: &TestDir) -> bool {
    let probe = t.write("probe32.c", "int main (void) { return 0; }\n");
    let ok = link_with(driver(t, "gcc"), &["-m32"], &[&probe], &t.path("probe32")).status.success();
    if !ok {
        eprintln!("skipping: no i386 C library");
    }
    ok
}

/// Does the host `as` accept `--gsframe`?
fn as_has_sframe(t: &TestDir) -> bool {
    let src = t.write("probe.s", ".text\n");
    let ok = Command::new("as")
        .args(["--gsframe", "-o"])
        .arg(t.path("probe.o"))
        .arg(&src)
        .output()
        .is_ok_and(|out| out.status.success());
    if !ok {
        eprintln!("skipping: as does not accept --gsframe");
    }
    ok
}

/// Run `command`, failing the test if it has not finished within two minutes.
#[track_caller]
fn output_within_timeout(command: &mut Command) -> Output {
    let timeout = std::time::Duration::from_secs(120);
    let (out, timed_out) = bald_test_support_drivers::output_with_timeout(command, timeout);
    assert!(!timed_out, "link did not finish (hang)");
    out
}

/// Run `exe` under `qemu` with `-L sysroot`, asserting it exits 0 and
/// returning its standard output.
#[track_caller]
fn qemu_stdout(qemu: &str, sysroot: &str, exe: &Path) -> String {
    let ran = qemu_run(qemu, sysroot, exe);
    assert!(ran.status.success(), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

/// A hex field (`ImageBase`, `SizeOfImage`, ...) of `objdump -p` output.
#[track_caller]
fn pe_field(headers: &str, field: &str) -> u64 {
    let line = headers.lines().find(|line| line.split_whitespace().next() == Some(field)).expect(field);
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
}

/// Value of the `.symtab` symbol `name` in `readelf -sW` output.
#[track_caller]
fn readelf_symbol(symbols: &str, name: &str) -> u64 {
    let fields: Vec<_> = symbols
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|f| f.len() >= 8 && f[7] == name)
        .unwrap_or_else(|| panic!("no {name} in:\n{symbols}"));
    u64::from_str_radix(fields[1], 16).unwrap()
}

/// `(address, file offset, size)` of section `name` in `readelf -SW` output.
#[track_caller]
fn readelf_section(sections: &str, name: &str) -> (u64, u64, u64) {
    let line = sections
        .lines()
        .filter_map(|l| l.split_once(']').map(|(_, rest)| rest))
        .find(|rest| rest.split_whitespace().next() == Some(name))
        .unwrap_or_else(|| panic!("no {name} in:\n{sections}"));
    let fields: Vec<_> = line.split_whitespace().collect();
    let hex = |s: &str| u64::from_str_radix(s, 16).unwrap();
    (hex(fields[2]), hex(fields[3]), hex(fields[4]))
}

/// The `len` bytes of `image` at virtual address `addr`, read with
/// `objdump -s`.
#[track_caller]
fn bytes_at(image: &Path, addr: u64, len: u64) -> Vec<u8> {
    let start = format!("--start-address={addr:#x}");
    let stop = format!("--stop-address={:#x}", addr + len);
    let dump = objdump(&["-s", &start, &stop], image);
    let mut hex = String::new();
    for line in dump.lines().filter(|line| line.starts_with(' ')) {
        let columns = line.split("  ").next().unwrap_or("");
        for group in columns.split_whitespace().skip(1) {
            hex.push_str(group);
        }
    }
    (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect()
}

#[track_caller]
fn parse_hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap_or_else(|_| panic!("not hex: {text}"))
}

/// Parse a hex number with or without a `0x` prefix.
#[track_caller]
fn parse_hex_field(text: &str) -> u64 {
    parse_hex(text.trim())
}

/// The value of symbol `name` in `nm` output.
#[track_caller]
fn nm_value(listing: &str, name: &str) -> u64 {
    let line = listing.lines().find(|l| l.split_whitespace().nth(2) == Some(name));
    let line = line.unwrap_or_else(|| panic!("no {name} in:\n{listing}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// The value of symbol `name` as `nm` prints it.
#[track_caller]
fn nm_address(file: &Path, name: &str) -> u64 {
    nm_value(&nm(&[], file), name)
}

/// The value `nm` reports for `name` in `image`.
#[track_caller]
fn nm_symbol(image: &Path, name: &str) -> u64 {
    nm(&[], image)
        .lines()
        .find_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() == 3 && fields[2] == name).then(|| parse_hex_field(fields[0]))
        })
        .unwrap_or_else(|| panic!("no symbol {name} in {}", image.display()))
}

/// The address of `name` in `nm` output, if listed.
fn find_nm_symbol(symbols: &str, name: &str) -> Option<u64> {
    symbols.lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        (fields.len() == 3 && fields[2] == name).then(|| u64::from_str_radix(fields[0], 16).unwrap())
    })
}

/// The value `nm` gives `symbol` in `image`.
#[track_caller]
fn nm_hex_address(image: &Path, symbol: &str) -> u64 {
    let symbols = nm(&[], image);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("no {symbol} in:\n{symbols}"));
    parse_hex(line.split_whitespace().next().unwrap())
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
