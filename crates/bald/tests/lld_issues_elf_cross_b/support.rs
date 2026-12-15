//! Small helpers shared by the reproducers: inputs are assembled or compiled
//! for a cross target in a [`TestDir`] and linked by Bald running as `ld.lld`.
//! Outputs are only inspected statically.

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_drivers::{uncached_in, write_fixture};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

pub struct Case {
    pub t: TestDir,
    lld: PathBuf,
}

/// A section header from `llvm-readelf -SW`.
pub struct Section {
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub entsize: u64,
}

/// A symbol from `llvm-readelf -sW`.
pub struct Symbol {
    pub value: u64,
    pub ndx: String,
}

impl Case {
    /// A fresh directory, or `None` (with a "skipping:" note) when one of
    /// `tools` is missing.
    pub fn new(tools: &[&str]) -> Option<Self> {
        if !tools_available(tools) {
            return None;
        }
        let t = TestDir::new();
        let lld = bald_as(t.dir.path(), "ld.lld");
        Some(Case { t, lld })
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.t.path(name)
    }

    pub fn write(&self, name: &str, text: &str) -> PathBuf {
        write_fixture(self.path(name), text)
    }

    fn produce(&self, mut command: Command, what: &str, output: PathBuf) -> Option<PathBuf> {
        let out = command.current_dir(self.t.dir.path()).output().unwrap();
        if out.status.success() {
            Some(output)
        } else {
            eprintln!("skipping: {what} failed:\n{}", String::from_utf8_lossy(&out.stderr));
            None
        }
    }

    /// `llvm-mc -triple=<triple> <flags>` on `source`, written to `name`.
    pub fn mc(&self, triple: &str, name: &str, source: &str, flags: &[&str]) -> Option<PathBuf> {
        let src = self.write(name, source);
        let obj = src.with_extension("o");
        let mut command = Command::new("llvm-mc");
        command.arg(format!("-triple={triple}")).args(flags).arg("-filetype=obj").arg(&src).arg("-o").arg(&obj);
        self.produce(command, &format!("llvm-mc for {name}"), obj)
    }

    /// `clang --target=<target> <flags> -c` on `source`, written to `name`.
    pub fn clang(&self, target: &str, name: &str, source: &str, flags: &[&str]) -> Option<PathBuf> {
        self.compile("clang", &[&format!("--target={target}")], name, source, flags)
    }

    /// `<compiler> <base> <flags> -c` on `source`, written to `name`.
    pub fn compile(&self, compiler: &str, base: &[&str], name: &str, source: &str, flags: &[&str]) -> Option<PathBuf> {
        let src = self.write(name, source);
        let obj = src.with_extension("o");
        let mut command = Command::new(compiler);
        command.args(base).args(flags).arg("-c").arg(&src).arg("-o").arg(&obj);
        self.produce(command, &format!("{compiler} for {name}"), obj)
    }

    /// Run Bald as `ld.lld` in the test directory.
    pub fn link(&self, args: &[&str], inputs: &[&Path]) -> Output {
        uncached_in(&self.lld, self.t.dir.path()).args(args).args(inputs).output().unwrap()
    }

    /// [`Case::link`] to `out`, which must succeed.
    #[track_caller]
    pub fn link_ok(&self, out: &str, args: &[&str], inputs: &[&Path]) -> PathBuf {
        let output = self.path(out);
        let result = self.link(&[args, &["-o", output.to_str().unwrap()]].concat(), inputs);
        assert!(result.status.success(), "ld.lld (Bald) failed to link {out}:\n{}", stderr(&result));
        output
    }
}

pub fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// Stdout of `program args file`, which must succeed.
#[track_caller]
pub fn view(program: &str, args: &[&str], file: &Path) -> String {
    let out = Command::new(program).args(args).arg(file).output().unwrap();
    assert!(out.status.success(), "{program} {args:?} {}: {}", file.display(), stderr(&out));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn hex(field: &str) -> u64 {
    u64::from_str_radix(field, 16).unwrap()
}

pub fn section(file: &Path, name: &str) -> Option<Section> {
    view("llvm-readelf", &["-SW"], file).lines().find_map(|line| {
        let (_, rest) = line.split_once(']')?;
        let fields: Vec<&str> = rest.split_whitespace().collect();
        (fields.len() >= 6 && fields[0] == name).then(|| Section {
            addr: hex(fields[2]),
            offset: hex(fields[3]),
            size: hex(fields[4]),
            entsize: hex(fields[5]),
        })
    })
}

/// The file bytes of section `name`.
pub fn section_bytes(file: &Path, name: &str) -> Vec<u8> {
    let section = section(file, name).unwrap_or_else(|| panic!("no {name} in {}", file.display()));
    let bytes = std::fs::read(file).unwrap();
    bytes[section.offset as usize..(section.offset + section.size) as usize].to_vec()
}

/// The first `.symtab` entry called `name`.
pub fn symbol(file: &Path, name: &str) -> Option<Symbol> {
    view("llvm-readelf", &["-sW"], file).lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        (fields.len() >= 8 && fields[7] == name && fields[0].ends_with(':'))
            .then(|| Symbol { value: hex(fields[1]), ndx: fields[6].to_owned() })
    })
}

#[track_caller]
pub fn symbol_value(file: &Path, name: &str) -> u64 {
    symbol(file, name).unwrap_or_else(|| panic!("no symbol {name} in {}", file.display())).value
}

/// `llvm-objdump -d` of one function, without raw bytes.
pub fn disassemble(file: &Path, function: &str) -> String {
    view("llvm-objdump", &["-d", "--no-show-raw-insn", &format!("--disassemble-symbols={function}")], file)
}

/// Whether Bald finds the gold plugin it links ELF bitcode with: macOS's
/// Homebrew LLVM ships none.
pub fn gold_plugin() -> bool {
    let found = bald_test_support_dynamic::elf_dynamic::clang_llvmgold_available();
    if !found {
        eprintln!("skipping: clang has no LLVMgold.so for ELF LTO");
    }
    found
}
