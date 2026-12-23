use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{P, assembler, bald, has, mingw_tool, run, tools};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub(crate) const I386: Target = Target { triple: "i686-w64-windows-gnu", emulation: "i386pe", prefix: "_" };
pub(crate) const X64: Target = Target { triple: "x86_64-w64-windows-gnu", emulation: "i386pep", prefix: "" };

pub(crate) const ARM64: Target = Target { triple: "aarch64-w64-windows-gnu", emulation: "arm64pe", prefix: "" };

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Target {
    pub(crate) triple: &'static str,
    pub(crate) emulation: &'static str,
    pub(crate) prefix: &'static str,
}

impl Target {
    pub(crate) fn gnu_tool(self, tool: &str) -> Option<String> {
        let arch = self.triple.split('-').next().unwrap();
        let program = mingw_tool(arch, tool);
        if has(&program) {
            Some(program)
        } else {
            eprintln!("skipping: {} case: {program} is required", self.triple);
            None
        }
    }

    pub(crate) fn assemble(self, t: &P, name: &str) -> PathBuf {
        let object = t.path(&format!("{name}.obj"));
        run(assembler(self.triple).arg("-o").arg(&object).arg(fixtures(name)));
        object
    }

    pub(crate) fn link(self, entry: &str, output: &Path) -> Command {
        let mut command = bald(entry, output);
        command.args(["-m", self.emulation]);
        command
    }
}

pub(crate) fn fixtures(name: &str) -> PathBuf {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/pe_upstream/fixtures")).join(name)
}

pub(crate) fn setup() -> Option<P> {
    if tools() {
        Some(P::new())
    } else {
        eprintln!("skipping: Clang and llvm-readobj are required");
        None
    }
}

pub(crate) fn directory(image: &Path, index: usize) -> (u32, u32) {
    let bytes = fs::read(image).unwrap();
    let optional = Le::get_at::<u32>(&bytes, 0x3c) as usize + 24;
    let directories = match Le::get_at::<u16>(&bytes, optional) {
        0x10b => optional + 96,
        0x20b => optional + 112,
        other => panic!("unexpected PE magic {other:#x}"),
    };
    let at = directories + index * 8;
    (Le::get_at::<u32>(&bytes, at), Le::get_at::<u32>(&bytes, at + 4))
}
