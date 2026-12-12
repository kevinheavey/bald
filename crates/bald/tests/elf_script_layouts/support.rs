//! Helpers shared by this binary's modules.
// Most of this binary's modules run only on Linux; elsewhere their
// helpers here go unused.
#![cfg_attr(not(target_os = "linux"), allow(dead_code))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, ScratchDir, driver_dir, scratch_dir, uncached_in, write_fixture};
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::process::Output;

pub(crate) fn bald(t: &TestDir, args: &[&str]) -> Output {
    let linker = bald_test_support_base::bald_as(t.dir.path(), "ld.bfd");
    uncached_in(&linker, t.dir.path()).args(args).output().expect("run bald")
}

/// `dir/bin/ld.lld`, a symlink to bald (selects the ld.lld personality).
pub(crate) fn bald_lld(dir: &Path) -> PathBuf {
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    bald_test_support_base::bald_as(&bin, "ld.lld")
}

/// Compile `source` (named `name`) with clang for `target`.
pub(crate) fn clang(t: &TestDir, target: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let src = t.write(name, source);
    let obj = src.with_extension("o");
    Command::new("clang")
        .arg(format!("--target={target}"))
        .args(flags)
        .arg("-c")
        .input_output(&src, &obj)
        .checked_output();
    obj
}

#[cfg(target_os = "linux")]
pub(crate) fn clang_dir() -> Option<TestDir> {
    TestDir::requiring(&["clang"], "clang is missing")
}

pub(crate) fn gcc(t: &TestDir, args: &[&str]) -> Output {
    uncached_in("gcc", t.path(""))
        .arg(format!("-B{}/", driver_dir(t, &["ld"]).display()))
        .args(args)
        .output()
        .expect("run gcc")
}

pub(crate) fn gcc_ok(t: &TestDir, args: &[&str]) {
    let out = gcc(t, args);
    assert!(out.status.success(), "gcc {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

pub(crate) fn gas(dir: &Path, name: &str, source: &str) -> PathBuf {
    let src =
        write_fixture(dir.join(format!("{name}.s")), format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n"));
    let obj = dir.join(format!("{name}.o"));
    Command::new("as").input_output(&src, &obj).checked_output();
    obj
}

pub(crate) fn readelf(args: &[&str], image: &Path) -> String {
    let out = Command::new("readelf").args(args).arg(image).checked_output();
    String::from_utf8(out.stdout).unwrap()
}

pub(crate) fn hex(s: &str) -> u64 {
    u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap()
}

pub(crate) fn host() -> bool {
    if elf_x86_64_host() {
        true
    } else {
        eprintln!("skipping: x86-64 ELF compiler required");
        false
    }
}

pub(crate) fn link(t: &TestDir, linker: &Path, args: &[&str]) -> Output {
    uncached_in(linker, t.path("")).args(args).output().expect("run bald")
}

pub(crate) fn link_ok(t: &TestDir, linker: &Path, args: &[&str]) {
    let out = link(t, linker, args);
    assert!(out.status.success(), "bald {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

pub(crate) fn nm_values(image: &Path) -> Vec<(String, u64)> {
    let out = Command::new("nm").arg(image).output().expect("run nm");
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| {
            let mut fields = line.split_whitespace();
            let value = u64::from_str_radix(fields.next()?, 16).ok()?;
            let _kind = fields.next()?;
            Some((fields.next()?.to_string(), value))
        })
        .collect()
}

pub(crate) fn write(t: &TestDir, name: &str, text: &str) -> PathBuf {
    t.write(name, text)
}

pub(crate) fn x86_64_tools() -> bool {
    let ok = cfg!(target_arch = "x86_64") && ["gcc", "readelf"].iter().all(|t| available(t));
    if !ok {
        eprintln!("skipping: needs an x86-64 host with gcc and readelf");
    }
    ok
}

pub(crate) fn stage_linkers(dir: &Path) {
    for name in ["ld", "ld.lld"] {
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), dir.join(name)).unwrap();
    }
}

/// An assembled a.o with both Bald linker names in a fresh directory.
pub(crate) struct AssemblyCase {
    pub(crate) dir: ScratchDir,
}

impl AssemblyCase {
    pub(crate) fn assembled(source: &str, script: Option<&str>) -> Self {
        let dir = scratch_dir();
        std::fs::write(dir.join("a.s"), source).unwrap();
        if let Some(script) = script {
            std::fs::write(dir.join("t.ld"), script).unwrap();
        }
        Command::new("as").args(["a.s", "-o", "a.o"]).current_dir(&dir).checked_output();
        stage_linkers(&dir);
        Self { dir }
    }

    pub(crate) fn link_object(&self, linker: &str, prefix: &[&str], args: &[&str]) {
        uncached_in(self.dir.join(linker), &self.dir)
            .args(["--no-fork", "a.o"])
            .args(prefix)
            .args(args)
            .args(["-o", "out"])
            .checked_output();
    }
}

/// The PT_LOAD offset, vaddr, paddr, filesz and memsz from readelf -lW.
pub(crate) fn load_fields(line: &str) -> Vec<u64> {
    line.split_whitespace().skip(1).take(5).map(hex).collect()
}

pub(crate) struct BinCase {
    _tmp: tempfile::TempDir,
    pub(crate) dir: PathBuf,
}

impl BinCase {
    pub(crate) fn new() -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().to_path_buf();
        stage_linkers(&dir);
        Self { _tmp: tmp, dir }
    }

    pub(crate) fn write(&self, name: &str, text: &str) {
        let path = self.dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    /// Assemble `source` into `object`.
    pub(crate) fn assemble(&self, object: &str, source: &str) {
        let src = format!("{object}.s");
        self.write(&src, source);
        Command::new("as").args([src.as_str(), "-o", object]).current_dir(&self.dir).checked_output();
    }

    pub(crate) fn run(&self, linker: &str, args: &[&str]) -> Output {
        let mut command = Command::new(self.dir.join(linker));
        let args = bald_test_support_lld::take_elf_flavor(&mut command, args);
        if command.get_args().len() == 0 && linker == "ld" {
            command.args(["-flavor", "ld.bfd"]);
        }
        command.arg("--no-fork").args(args).current_dir(&self.dir).env("BALD_CACHE", "0").output().unwrap()
    }

    pub(crate) fn link(&self, linker: &str, args: &[&str]) {
        let out = self.run(linker, args);
        assert!(out.status.success(), "{linker} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    }

    pub(crate) fn tool(&self, tool: &str, args: &[&str]) -> String {
        let out = Command::new(tool).args(args).current_dir(&self.dir).checked_output();
        String::from_utf8(out.stdout).unwrap()
    }
}

/// x86-64 assembly links compared across GNU ld, LLD and bald.
pub(crate) mod script {
    use bald_test_support_host_tools::asm_links::AsmLinks;
    use bald_test_support_host_tools::gnu_ld;
    use bald_test_support_lld::{Flavor, reference_lld_path};
    use std::path::{Path, PathBuf};

    const START: &str = ".text\n.global _start\n_start: mov $60,%eax; mov $23,%edi; syscall\n";

    pub(crate) fn setup() -> Option<AsmLinks> {
        let t = AsmLinks::ready(&[], true)?;
        t.obj("start", START);
        Some(t)
    }

    /// The reference linker or bald, under the GNU or LLD personality.
    pub(crate) fn linker(t: &AsmLinks, lld: bool, reference: bool) -> PathBuf {
        match (reference, lld) {
            (true, true) => reference_lld_path(Flavor::LdLld),
            (true, false) => gnu_ld(),
            (false, true) => t.bald("ld.lld"),
            (false, false) => t.bald("ld.bfd"),
        }
    }

    pub(crate) fn link(t: &AsmLinks, linker: &Path, script: &str, flags: &[&str], objects: &[&str]) {
        t.write("script.ld", script);
        t.link_ok(linker, &[&["-T", "script.ld"], flags, objects].concat());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn linkers(t: &TestDir) -> [PathBuf; 2] {
    let lld = t.path("ld.lld");
    bald_test_support_base::fs::make_file_link(bald_bfd_executable(), &lld).unwrap();
    [bald_bfd_executable(), lld]
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn host_assembly(name: &str, source: &str) -> Option<TestDir> {
    let mut t = host().then(TestDir::new)?;
    t.compile(name, source, &[]);
    Some(t)
}
