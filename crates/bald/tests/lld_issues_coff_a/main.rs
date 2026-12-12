//! Reproducers from open LLD issues (github.com/llvm/llvm-project) for the
//! PE/COFF port (`lld-link`), run against Bald under the `lld-link`
//! personality. Each test asserts the behaviour the issue (or link.exe) says
//! is correct; tests Bald fails because it shares the LLD bug are ignored.
#![cfg(not(windows))]

mod diagnostics;
mod driver;
mod layout;
mod resolution;

use bald_test_support_drivers::write_fixture;
use bald_test_support_pe::pe::{P, bald_as_lld_link, has, header_field, hex, read_at_rva, run, tools};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A scratch directory when clang, llvm-mc and llvm-readobj can build and
/// inspect COFF; `None` (with a note) otherwise.
fn ready() -> Option<P> {
    if !tools() || !has("llvm-mc") || !has("llvm-lib") || !has("llvm-objdump") {
        eprintln!("skipping: COFF tools unavailable");
        return None;
    }
    Some(P::new())
}

/// Assemble `source` for `triple` into `<name>.obj`.
fn asm_for(t: &P, triple: &str, name: &str, source: &str) -> PathBuf {
    let path = write_fixture(t.path(&format!("{name}.s")), source);
    let object = t.path(&format!("{name}.obj"));
    run(Command::new("llvm-mc").args(["-triple", triple, "-filetype=obj", "-o"]).arg(&object).arg(&path));
    object
}

/// Assemble x86-64 MSVC `source` into `<name>.obj`.
fn asm(t: &P, name: &str, source: &str) -> PathBuf {
    asm_for(t, "x86_64-windows-msvc", name, source)
}

/// Bald as `lld-link`, linking a console program entered at
/// `mainCRTStartup` without default libraries into `out`.
fn console(t: &P, out: &Path) -> Command {
    let mut command = bald_as_lld_link(t.dir.path());
    command
        .args(["/entry:mainCRTStartup", "/subsystem:console", "/nodefaultlib"])
        .arg(format!("/out:{}", out.display()));
    command
}

fn stderr_of(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// Exit status of `image` run under Wine, when Wine is available.
fn wine_exit(image: &Path) -> Option<i32> {
    let mut command = bald_test_support_pe::pe::pe_command(image)?;
    command.output().unwrap().status.code()
}

/// The 64-bit value in the image slot the first RIP-relative `movq` loads
/// (a `.refptr` slot for a weak or external reference).
fn first_rip_load_value(image: &Path) -> u64 {
    let listing = run(Command::new("llvm-objdump").arg("-d").arg(image));
    let line = listing
        .lines()
        .find(|line| line.contains("movq") && line.contains("(%rip)"))
        .unwrap_or_else(|| panic!("no RIP-relative load in {listing}"));
    let target = hex(line.rsplit("# ").next().unwrap().split_whitespace().next().unwrap());
    let base = hex(&header_field(image, "ImageBase"));
    let bytes = read_at_rva(image, target - base, 8);
    u64::from_le_bytes(bytes.try_into().unwrap())
}
