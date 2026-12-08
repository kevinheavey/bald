//! Reproducers from open LLD issues (github.com/llvm/llvm-project) for the
//! Mach-O port (ld64.lld), run against Bald under its `ld64.lld` personality.
//! Linux hosts cannot run the outputs, so each test checks them statically.
#![cfg(not(windows))]

mod links;
mod malformed_objects;

use bald_test_support_base::bald_as;
use bald_test_support_macho::macho::{Md, assert_success, have_tools, llvm_tool};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A scratch directory holding `ld64.lld` (a link to Bald) and the inputs.
pub(crate) struct Lab {
    pub(crate) md: Md,
}

impl Lab {
    /// A lab, or none (saying why) when clang or the LLVM tools are missing.
    pub(crate) fn new() -> Option<Lab> {
        let tools = ["llvm-mc", "yaml2obj", "llvm-objdump"]
            .iter()
            .all(|tool| llvm_tool(tool).arg("--version").output().is_ok_and(|out| out.status.success()));
        if !have_tools() || !tools {
            eprintln!("skipping: clang, llvm-mc, yaml2obj or llvm-objdump for Mach-O is missing");
            return None;
        }
        Some(Lab { md: Md::new() })
    }

    pub(crate) fn path(&self, name: &str) -> PathBuf {
        self.md.path(name)
    }

    pub(crate) fn write(&self, name: &str, bytes: impl AsRef<[u8]>) -> PathBuf {
        let path = self.path(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, bytes).unwrap();
        path
    }

    /// Assemble `source` for `triple` with llvm-mc.
    pub(crate) fn asm(&self, triple: &str, name: &str, source: &str) -> PathBuf {
        let source_path = self.write(&format!("{name}.s"), source);
        let object = self.path(&format!("{name}.o"));
        let out = llvm_tool("llvm-mc")
            .arg(format!("-triple={triple}"))
            .args(["-filetype=obj", "-o"])
            .arg(&object)
            .arg(&source_path)
            .output()
            .unwrap();
        assert_success(&out, "llvm-mc");
        object
    }

    /// Compile `source` (named `name`, which carries its extension) for
    /// `target` with `flags`.
    pub(crate) fn cc(&self, target: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
        let source_path = self.write(name, source);
        let object = source_path.with_extension("o");
        let compiler = if name.ends_with(".cpp") { "clang++" } else { "clang" };
        let out = Command::new(compiler)
            .args(["-target", target])
            .args(flags)
            .arg("-c")
            .arg(&source_path)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert_success(&out, compiler);
        object
    }

    /// Turn the Mach-O YAML `text` into the object `name` with yaml2obj.
    pub(crate) fn yaml(&self, name: &str, text: &str) -> PathBuf {
        let yaml = self.write(&format!("{name}.yaml"), text);
        let object = self.path(name);
        let out = llvm_tool("yaml2obj").arg(&yaml).arg("-o").arg(&object).output().unwrap();
        assert_success(&out, "yaml2obj");
        object
    }

    /// A libSystem text stub for arm64 and x86_64 exporting `symbols`.
    pub(crate) fn system_stub(&self, symbols: &str) -> PathBuf {
        self.write(
            "libSystem.tbd",
            format!(
                "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos, x86_64-macos ]\n\
                 install-name: '/usr/lib/libSystem.B.dylib'\ncurrent-version: 1\nexports:\n\
                 \x20 - targets: [ arm64-macos, x86_64-macos ]\n    symbols: [ dyld_stub_binder{symbols} ]\n...\n"
            ),
        )
    }

    /// Run Bald as `ld64.lld` with `args` from the lab directory.
    pub(crate) fn run<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        let linker = bald_as(self.md.dir.path(), "ld64.lld");
        let out = Command::new(linker)
            .current_dir(self.md.dir.path())
            .env("BALD_CACHE", "0")
            .env("BALD_INCREMENTAL", "0")
            .args(args)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.contains("panicked at"), "Bald panicked on {:?}:\n{stderr}", self.show(args));
        assert!(out.status.code().is_some(), "Bald was killed by a signal on {:?}:\n{stderr}", self.show(args));
        out
    }

    fn show<S: AsRef<OsStr>>(&self, args: &[S]) -> Vec<String> {
        args.iter().map(|a| a.as_ref().to_string_lossy().into_owned()).collect()
    }

    /// Link `inputs` for macOS 11 on `arch` with `flags`, writing `out`.
    pub(crate) fn link(&self, arch: &str, out: &str, inputs: &[&Path], flags: &[&str]) -> Output {
        let mut args: Vec<&OsStr> = ["-arch", arch, "-platform_version", "macos", "11.0", "11.0", "-o", out]
            .into_iter()
            .map(OsStr::new)
            .collect();
        args.extend(flags.iter().map(OsStr::new));
        args.extend(inputs.iter().map(|p| p.as_os_str()));
        self.run(&args)
    }

    /// [`Lab::link`] that must succeed; the output path.
    pub(crate) fn link_ok(&self, arch: &str, out: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
        let result = self.link(arch, out, inputs, flags);
        assert_success(&result, &format!("bald -arch {arch} {flags:?} {inputs:?}"));
        self.path(out)
    }
}

/// The stdout of `llvm-objdump --macho <flags> <path>`.
pub(crate) fn objdump(flags: &[&str], path: &Path) -> String {
    let out = llvm_tool("llvm-objdump").arg("--macho").args(flags).arg(path).output().unwrap();
    assert_success(&out, "llvm-objdump");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Each second-level `__unwind_info` entry as `(function offset, encoding)`.
pub(crate) fn unwind_entries(path: &Path) -> Vec<(u64, u32)> {
    let text = objdump(&["--unwind-info"], path);
    let hex = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap();
    text.lines()
        .filter_map(|line| {
            let (_, rest) = line.split_once("function offset=")?;
            let (offset, rest) = rest.split_once(',')?;
            let (_, encoding) = rest.split_once("encoding")?;
            let encoding = encoding.split_once('=')?.1.trim();
            Some((hex(offset), hex(encoding) as u32))
        })
        .collect()
}
