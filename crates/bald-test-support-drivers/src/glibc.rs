//! Link glibc fixtures and inspect the resulting ELF images.
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Finish a fixture link with the output after all inputs and linker flags.
#[track_caller]
pub fn link_image(t: &TestDir, name: &str, command: &mut Command, what: &str) -> PathBuf {
    let image = t.path(name);
    output_ok(command.arg("-o").arg(&image), what);
    image
}

/// Link a glibc fixture with `cc`, placing objects before the flags.
#[track_caller]
pub fn cc_image(t: &TestDir, name: &str, inputs: &[&Path], flags: &[&str], what: &str) -> PathBuf {
    link_image(t, name, with_bald("cc", t).args(inputs).args(flags), what)
}

/// Build a glibc loader fixture keeping all of its direct dependencies.
fn loader_inputs(t: &TestDir, object: &Path, dependencies: &[&Path]) -> Command {
    let mut command = with_bald("cc", t);
    command.arg("-Wl,--no-as-needed").arg(object).args(dependencies);
    command
}

pub fn loader_module(t: &TestDir, object: &Path, dependencies: &[&Path], soname: &str, flags: &[&str]) -> Command {
    let mut command = loader_inputs(t, object, dependencies);
    command.arg("-shared").arg(format!("-Wl,-soname,{soname}")).args(flags);
    command
}

pub fn loader_program(t: &TestDir, object: &Path, dependencies: &[&Path], flags: &[&str]) -> Command {
    let mut command = loader_inputs(t, object, dependencies);
    command.args(["-pie", "-ldl"]).args(flags);
    command
}

/// Find PT_INTERP in the program headers from `readelf -Wl`.
pub fn program_interpreter(headers: &str) -> Option<PathBuf> {
    headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'))
        .map(PathBuf::from)
}
