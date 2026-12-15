//! Helpers shared by this binary's modules.
// Most of this binary's modules run only on Linux; elsewhere their
// helpers here go unused.
#![cfg_attr(not(target_os = "linux"), allow(dead_code))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::Output;

pub(crate) fn link(input: &Path, output: &Path, flags: &[&str]) -> Output {
    let mut command = Command::new(bald_bfd_executable());
    let flags = bald_test_support_lld::take_elf_flavor(&mut command, flags);
    command.env("BALD_CACHE", "0");
    link_objects(command, output, &[input], &flags)
}

pub(crate) fn test_dir() -> Option<TestDir> {
    ready().then(TestDir::new)
}

pub(crate) fn with_image(t: TestDir) -> (TestDir, PathBuf) {
    let image = t.path("image");
    (t, image)
}

pub(crate) fn cross_object(t: &TestDir, target: &str, name: &str, source: &str) -> PathBuf {
    bald_test_support_base::elf_tools::clang_object(&t.path(name), source, &["-target", target])
}

pub(crate) fn asm_links() -> Option<AsmLinks> {
    ready().then(AsmLinks::new)
}

fn ready() -> bool {
    if available("clang") {
        true
    } else {
        eprintln!("skipping: clang required for cross ELF relocation tests");
        false
    }
}

pub(crate) fn records(image: &Path, what: &str) -> Vec<String> {
    readelf_stdout(&["-rW"], image).lines().filter(|line| line.contains(what)).map(str::to_owned).collect()
}

pub(crate) fn refused(out: Output, what: &str) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "linked; expected a refusal ({what})");
    assert!(stderr.contains(what), "{stderr}");
}

pub(crate) fn success(out: Output) {
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// Select GNU or LLD explicitly, independent of the default or inherited environment.
pub(crate) fn link_as(t: &TestDir, lld: bool, image: &Path, inputs: &[&Path], flags: &[&str]) -> Output {
    let program = if lld { bald_as(t.dir.path(), "ld.lld") } else { bald_bfd_executable() };
    let mut command = uncached(program);
    command.args(["-flavor", if lld { "ld.lld" } else { "ld.bfd" }]);
    link_objects(command, image, inputs, flags)
}

/// Select the dialect by executable name alone, either `ld` or `ld.lld`.
pub(crate) fn link_by_name(t: &TestDir, lld: bool, image: &Path, inputs: &[&Path], flags: &[&str]) -> Output {
    let program = if lld { bald_as(t.dir.path(), "ld.lld") } else { bald_bfd_executable() };
    link_objects(uncached(program), image, inputs, flags)
}

pub(crate) fn link_objects(mut command: Command, image: &Path, inputs: &[&Path], flags: &[&str]) -> Output {
    command.args(["--no-fork", "--threads=1"]).args(flags).args(inputs).output_file(image).output().unwrap()
}

/// Keep Bald's thread controls out of reference linker invocations.
pub(crate) fn threaded_command(linker: &Path, threads: &str, flags: &[&str]) -> Command {
    let mut command = uncached(linker);
    command.args(flags);
    if linker == bald_bfd_executable() {
        command.args(["--no-fork", threads]);
    }
    command
}

pub(crate) fn link_assembly(t: &AsmLinks, target: &str, source: &str, flags: &[&str]) -> Output {
    let object = t.obj_for("input", target, &[], source);
    // GNU mode links for the host's x86-64 emulation unless told otherwise.
    let emulation: &[&str] = if target.starts_with("i386") { &["-m", "elf_i386"] } else { &[] };
    t.link(&t.bald("ld.bfd"), &[&["--threads=1"], emulation, flags, &[object.as_str()]].concat())
}

pub(crate) fn assembly_image(t: &AsmLinks, target: &str, source: &str, flags: &[&str]) -> Image {
    success(link_assembly(t, target, source, flags));
    Image::read(&t.path("out"))
}
