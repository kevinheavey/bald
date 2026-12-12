//! Reproducers from open LLD issues (github.com/llvm/llvm-project), run
//! against Bald's ELF x86-64 `ld.lld` personality to check whether Bald
//! shares each bug. Each test names the issue it comes from and asserts the
//! behaviour the issue (or GNU ld) says is correct; a test Bald fails is
//! ignored with the reason.

#![cfg(not(windows))]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, output_ok};
use bald_test_support_base::elf_tools::{read_at_va, readelf_stdout, sym_addr_opt, tools_available};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::Duration;

mod lto;
mod scripts;
mod symbols;

/// A test directory with Bald staged as `ld.lld` in it.
struct Fixture {
    t: TestDir,
    lld: PathBuf,
}

impl Fixture {
    /// `None` (after saying why) unless this host can assemble x86-64 ELF
    /// and has every tool in `tools`.
    fn new(tools: &[&str]) -> Option<Self> {
        if !elf_x86_64_host() {
            eprintln!("skipping: not an x86-64 ELF host");
            return None;
        }
        if !tools_available(tools) {
            return None;
        }
        let t = TestDir::new();
        let lld = bald_as(t.dir.path(), "ld.lld");
        Some(Fixture { t, lld })
    }

    fn path(&self, name: &str) -> PathBuf {
        self.t.path(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        write_fixture(self.path(name), text)
    }

    /// Assemble `source` for x86-64 Linux with `llvm-mc`.
    fn asm(&self, name: &str, source: &str) -> PathBuf {
        let src = self.write(&format!("{name}.s"), source);
        let obj = self.path(&format!("{name}.o"));
        Command::new("llvm-mc")
            .args(["-filetype=obj", "-triple=x86_64-pc-linux"])
            .arg(&src)
            .arg("-o")
            .arg(&obj)
            .checked_output();
        obj
    }

    /// Build an object from `yaml2obj` YAML.
    fn yaml(&self, name: &str, yaml: &str) -> PathBuf {
        let src = self.write(&format!("{name}.yaml"), yaml);
        let obj = self.path(&format!("{name}.o"));
        Command::new("yaml2obj").arg(&src).arg("-o").arg(&obj).checked_output();
        obj
    }

    /// Compile `source` with `compiler <flags> -c`.
    fn cc(&self, compiler: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
        let src = self.write(name, source);
        let obj = src.with_extension("o");
        output_ok(
            Command::new(compiler).args(flags).arg("-c").arg(&src).arg("-o").arg(&obj).current_dir(self.t.dir.path()),
            compiler,
        );
        obj
    }

    /// Bald as `ld.lld`, run in the test directory.
    fn lld(&self) -> Command {
        let mut command = Command::new(&self.lld);
        command.current_dir(self.t.dir.path());
        command
    }

    fn link<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        self.lld().args(args).output().expect("run bald as ld.lld")
    }

    #[track_caller]
    fn link_ok<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        let out = self.link(args);
        assert!(out.status.success(), "ld.lld failed:\n{}", String::from_utf8_lossy(&out.stderr));
        out
    }

    /// Run `ld.lld <args>`, killing it after `limit`: `None` if it hung.
    fn link_within<S: AsRef<OsStr>>(&self, args: &[S], limit: Duration) -> Option<(bool, String)> {
        let mut child = self.lld().args(args).stdout(Stdio::null()).stderr(Stdio::piped()).spawn().unwrap();
        let mut stderr = child.stderr.take().unwrap();
        let reader = std::thread::spawn(move || {
            let mut text = String::new();
            std::io::Read::read_to_string(&mut stderr, &mut text).ok();
            text
        });
        let status = bald_test_support_drivers::wait_child(&mut child, limit)?;
        Some((status.success(), reader.join().unwrap()))
    }
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// A clean failure: exit status 1 (not a panic, abort or signal).
#[track_caller]
fn assert_clean_failure(out: &Output, what: &str) {
    let text = stderr(out);
    assert!(
        out.status.code() == Some(1) && !text.contains("panicked") && !text.trim().is_empty(),
        "{what}: expected a clean diagnostic, got {:?}\n{text}",
        out.status
    );
}

/// (address, file offset, size, alignment) of section `name`.
fn section(image: &Path, name: &str) -> Option<(u64, u64, u64, u64)> {
    let text = readelf_stdout(&["-SW"], image);
    text.lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let at = fields.iter().position(|field| *field == name)?;
        let hex = |i: usize| u64::from_str_radix(fields.get(i)?, 16).ok();
        Some((hex(at + 2)?, hex(at + 3)?, hex(at + 4)?, fields.last()?.parse().ok()?))
    })
}

/// The file bytes of section `name`.
fn section_bytes(image: &Path, name: &str) -> Vec<u8> {
    let (_, offset, size, _) = section(image, name).unwrap_or_else(|| panic!("no {name} in {}", image.display()));
    std::fs::read(image).unwrap()[offset as usize..(offset + size) as usize].to_vec()
}

/// (offset, vaddr, paddr, filesz, memsz) of each program header of `kind`.
fn segments(image: &Path, kind: &str) -> Vec<(u64, u64, u64, u64, u64)> {
    let text = readelf_stdout(&["-lW"], image);
    text.lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.first() != Some(&kind) {
                return None;
            }
            let hex = |i: usize| u64::from_str_radix(fields.get(i)?.trim_start_matches("0x"), 16).ok();
            Some((hex(1)?, hex(2)?, hex(3)?, hex(4)?, hex(5)?))
        })
        .collect()
}

fn symbol(image: &Path, name: &str) -> Option<u64> {
    sym_addr_opt(image, name)
}
