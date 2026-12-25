//! Executable PC-relative imports need addresses supplied by the loader.

use bald_test_support_drivers::{CheckedCommand, write_fixture};
use bald_test_support_elf::elf_harness::bald_ld;
use bald_test_support_lld::{Flavor, reference_lld};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use bald_test_support_base::elf_tools::{read_at_va, readelf_stdout, sym_addr};

struct Fixture {
    dir: tempfile::TempDir,
    arch: &'static str,
}

fn imported_address(image: &Path, name: &str) -> u64 {
    bald_test_support_elf::elf_metadata::dynamic_symbol_address(&readelf_stdout(&["--dyn-syms", "-W"], image), name)
}

impl Fixture {
    fn new(arch: &'static str) -> Option<Self> {
        let fixture = Self { dir: tempfile::tempdir().unwrap(), arch };
        let source = write_fixture(fixture.dir.path().join("probe.s"), ".text\nret\n");
        let ok = Command::new("clang")
            .args(["-target", &format!("{arch}-linux-gnu"), "-c"])
            .input_output(source, fixture.dir.path().join("probe.o"))
            .output()
            .is_ok_and(|output| output.status.success());
        if ok {
            Some(fixture)
        } else {
            eprintln!("skipping: {arch} clang unavailable");
            None
        }
    }

    fn compile(&self, name: &str, source: &str) -> PathBuf {
        bald_test_support_base::elf_tools::clang_object(
            &self.dir.path().join(format!("{name}.s")),
            source,
            &["-target", &format!("{}-linux-gnu", self.arch)],
        )
    }

    fn provider(&self, protected: bool) -> PathBuf {
        let object = self.compile(
            "provider",
            &format!(
                ".text\n.option norvc\n.globl func\n.type func,@function\n{}\n\
             func: li a0,42\nret\n.data\n.globl data\n.type data,@object\n.size data,4\ndata: .word 42\n",
                if protected { ".protected func" } else { "" }
            ),
        );
        let library = self.dir.path().join("libprovider.so");
        reference_lld(Flavor::LdLld)
            .args([
                "-m",
                if self.arch == "riscv32" { "elf32lriscv" } else { "elf64lriscv" },
                "-shared",
                "-soname",
                "libprovider.so",
                "-o",
            ])
            .arg(&library)
            .arg(object)
            .checked_output();
        library
    }

    fn link(&self, objects: &[&Path], flags: &[&str]) -> Output {
        bald_ld()
            .args(["-flavor", "gnu", "--no-fork", "--threads=1", "-e", "_start", "-o"])
            .arg(self.dir.path().join("out.elf"))
            .args(flags)
            .args(objects)
            .output()
            .unwrap()
    }
}

#[test]
fn pcrel_address_loads_create_canonical_function_and_data_copy_addresses() {
    for arch in ["riscv32", "riscv64"] {
        let Some(t) = Fixture::new(arch) else {
            continue;
        };
        let library = t.provider(false);
        for mode in ["--no-pie", "-pie"] {
            for partial in [false, true] {
                let mut object = t.compile(
                    "client",
                    ".text\n.option norvc\n.globl _start\n_start:\n\
                    lla a0,func\nlla a1,data\nret\n",
                );
                if partial {
                    let output = t.link(&[&object], &["-r"]);
                    assert!(output.status.success(), "{output:?}");
                    object = t.dir.path().join("partial.o");
                    std::fs::copy(t.dir.path().join("out.elf"), &object).unwrap();
                }
                let output = t.link(&[&object, &library], &[mode]);
                assert!(output.status.success(), "{arch} {mode}: {output:?}");
                let image = t.dir.path().join("out.elf");
                let relocs = readelf_stdout(&["-rW"], &image);
                assert!(relocs.contains("R_RISCV_COPY") && relocs.contains("data"), "{relocs}");
                assert!(relocs.contains("R_RISCV_JUMP_SLOT") && relocs.contains("func"), "{relocs}");
                let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &image);
                let canonical = dynsyms.lines().any(|line| {
                    let fields: Vec<_> = line.split_whitespace().collect();
                    fields.len() >= 8
                        && fields[7] == "func"
                        && fields[6] == "UND"
                        && !fields[1].trim_start_matches('0').is_empty()
                });
                assert!(canonical, "missing canonical function address: {dynsyms}");
                let start = sym_addr(&image, "_start");
                for (offset, symbol) in [(0, "func"), (8, "data")] {
                    let bytes = read_at_va(&image, start + offset, 8);
                    let high = u32::from_le_bytes(bytes[..4].try_into().unwrap());
                    let low = u32::from_le_bytes(bytes[4..].try_into().unwrap());
                    let delta = (high & 0xffff_f000) as i32 as i64 + (low as i32 >> 20) as i64;
                    assert_eq!(start as i64 + offset as i64 + delta, imported_address(&image, symbol) as i64);
                    assert_ne!(imported_address(&image, symbol), 0);
                }
            }
        }
    }
}

#[test]
fn direct_branches_call_protected_imports_without_taking_their_address() {
    for arch in ["riscv32", "riscv64"] {
        let Some(t) = Fixture::new(arch) else {
            continue;
        };
        for protected in [false, true] {
            let library = t.provider(protected);
            for instruction in [
                "jal ra,func",
                ".reloc .,R_RISCV_BRANCH,func\n.4byte 0x00000063",
                ".reloc .,R_RISCV_RVC_BRANCH,func\n.2byte 0xc101",
                ".reloc .,R_RISCV_RVC_JUMP,func\n.2byte 0xa001",
            ] {
                let object =
                    t.compile("call", &format!(".text\n.option norvc\n.globl _start\n_start:\n{instruction}\nret\n"));
                for mode in ["--no-pie", "-pie"] {
                    let output = t.link(&[&object, &library], &[mode]);
                    assert!(output.status.success(), "{arch} {mode} protected={protected}: {output:?}");
                    let image = t.dir.path().join("out.elf");
                    let relocs = readelf_stdout(&["-rW"], &image);
                    assert!(relocs.contains("R_RISCV_JUMP_SLOT") && relocs.contains("func"), "{relocs}");
                }
            }
            if protected {
                let object = t.compile("address", ".text\n.globl _start\n_start: lla a0,func\nret\n");
                let output = t.link(&[&object, &library], &["--no-pie"]);
                assert!(!output.status.success(), "protected function address was accepted");
                assert!(String::from_utf8_lossy(&output.stderr).contains("cannot preempt symbol `func'"));
            }
        }
    }
}

#[test]
fn relative_words_point_at_the_copy_and_canonical_plt() {
    for arch in ["riscv32", "riscv64"] {
        let Some(t) = Fixture::new(arch) else {
            continue;
        };
        let library = t.provider(false);
        let object = t.compile(
            "words",
            ".text\n.globl _start\n_start: ret\n\
            .data\n.globl fields\nfields:\n.reloc .,R_RISCV_32_PCREL,data\n.word 0\n\
            .reloc .,R_RISCV_32_PCREL,func\n.word 0\n",
        );
        for mode in ["--no-pie", "-pie"] {
            let output = t.link(&[&object, &library], &[mode]);
            assert!(output.status.success(), "{arch} {mode}: {output:?}");
            let image = t.dir.path().join("out.elf");
            let fields = sym_addr(&image, "fields");
            for (offset, name) in [(0, "data"), (4, "func")] {
                let value = read_at_va(&image, fields + offset, 4);
                let value = i32::from_le_bytes(value.try_into().unwrap()) as i64;
                assert_eq!(fields as i64 + offset as i64 + value, imported_address(&image, name) as i64);
                assert_ne!(imported_address(&image, name), 0);
            }
        }
    }
}

/// An RV32 `.dword` that names an address in a position-independent image.
/// glibc's configure turns static PIE off unless it becomes an
/// `R_RISCV_RELATIVE`, as with GNU ld.
#[test]
fn rv32_eight_byte_words_are_relative_in_gnu_mode() {
    let Some(t) = Fixture::new("riscv32") else {
        return;
    };
    let object = t.compile(
        "words",
        ".text\n.globl _start\n_start: nop\n.data\n.globl words\nwords: .dword _start\n.dword local+4\nlocal: .word 7\n",
    );
    let image = t.dir.path().join("out.elf");
    let link = |flags: &[&str]| {
        let mut linker = bald_ld();
        linker.args(["--flavor", "ld.bfd", "-m", "elf32lriscv", "-o"]).arg(&image).args(flags).arg(&object);
        linker.output().unwrap()
    };
    for flags in [&["-static", "-pie", "--no-dynamic-linker"][..], &["-shared", "-Bsymbolic"]] {
        let output = link(flags);
        assert!(output.status.success(), "{flags:?}: {output:?}");
        let (start, words) = (sym_addr(&image, "_start"), sym_addr(&image, "words"));
        let relocs = readelf_stdout(&["-rW"], &image);
        let mut rows: Vec<Vec<u64>> = relocs
            .lines()
            .filter(|line| line.contains("R_RISCV_"))
            .map(|line| {
                assert!(line.contains("R_RISCV_RELATIVE"), "{relocs}");
                let fields: Vec<_> = line.split_whitespace().collect();
                [fields[0], fields[3]].map(|field| u64::from_str_radix(field, 16).unwrap()).to_vec()
            })
            .collect();
        rows.sort();
        assert_eq!(rows, [[words, start], [words + 8, words + 20]], "{relocs}");
        for high in [words + 4, words + 12] {
            assert_eq!(read_at_va(&image, high, 4), [0; 4]);
        }
    }
    assert!(!link(&["-shared"]).status.success(), "the loader cannot fill a word for `_start`");
}
