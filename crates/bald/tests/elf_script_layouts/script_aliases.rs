// These fixtures use the Linux x86-64 dynamic loader.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use crate::support::host;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::fs::make_file_link;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::path::{Path, PathBuf};
use std::process::Command;

fn loader(t: &TestDir) -> PathBuf {
    let source = write_fixture(
        t.path("loader.c"),
        "#include <dlfcn.h>\n\
         int main(int argc, char **argv) {\n\
           void *h = dlopen(argv[1], RTLD_NOW);\n\
           if (!h) return 100;\n\
           void *expected = dlsym(h, argv[2]);\n\
           void *alias = dlsym(h, argv[3]);\n\
           void *(*get)(void) = dlsym(h, \"get\");\n\
           if (!expected || !alias || !get) return 101;\n\
           if (alias != expected) return 102;\n\
           return get() == (void *)((char *)expected + (argc > 4 ? 3 : 0)) ? 0 : 103;\n}\n",
    );
    let exe = t.path("loader");
    Command::new("cc").arg(source).args(["-ldl", "-o"]).arg(&exe).checked_as("compile alias loader");
    exe
}

fn link(t: &TestDir, linker: &Path, output: &Path, flags: &[&str]) {
    Command::new(linker)
        .env("BALD_CACHE", "0")
        .args(["--no-fork", "-shared"])
        .args(flags)
        .arg("-o")
        .arg(output)
        .args(&t.objects)
        .checked_as("cold shared alias link");
}

fn symbol_section(table: &str, name: &str) -> String {
    table
        .lines()
        .find(|line| line.split_whitespace().last() == Some(name))
        .unwrap_or_else(|| panic!("missing {name}:\n{table}"))
        .split_whitespace()
        .nth(6)
        .unwrap()
        .to_owned()
}

#[test]
fn marker_shaped_aliases_keep_the_target_section_in_dynsym() {
    let Some(mut t) = host().then(TestDir::new) else { return };
    t.compile(
        "markers.s",
        ".text\n.globl get\n.type get,@function\n\
         get: lea __start_items(%rip),%rax\n ret\n\
         .section items,\"aw\",@progbits\n.long 37\n\
         .section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let loader = loader(&t);
    let lld = t.path("ld.lld");
    make_file_link(bald_bfd_executable(), &lld).unwrap();
    for linker in [bald_bfd_executable(), lld] {
        for threads in ["--threads=1", "--threads=8"] {
            for alias in ["__start_other", "__stop_other"] {
                let library = t.path("markers.so");
                link(
                    &t,
                    &linker,
                    &library,
                    &[
                        threads,
                        "--gc-sections",
                        "-z",
                        "nostart-stop-gc",
                        &format!("--defsym={alias}=middle"),
                        "--defsym=middle=__start_items",
                    ],
                );
                Command::new(&loader)
                    .arg(&library)
                    .args(["__start_items", alias])
                    .checked_as("load marker-shaped alias");
                for table in ["--dyn-syms", "--syms"] {
                    let symbols = readelf_stdout(&[table, "-W"], &library);
                    assert_eq!(symbol_section(&symbols, alias), symbol_section(&symbols, "__start_items"));
                }
            }
        }
    }
}

#[test]
fn aliases_of_absolute_script_symbols_stay_absolute() {
    let Some(mut t) = host().then(TestDir::new) else { return };
    t.compile(
        "absolute.s",
        ".text\n.globl get\n.type get,@function\nget: mov pointer(%rip),%rax\n ret\n\
         .data\npointer: .quad alias+3\n\
         .section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    // The loader compares both the export and its stored address, including
    // the relocation's addend.
    let script = t.path("fixed.ld");
    let script_flag = script.to_str().unwrap();
    let loader = loader(&t);
    let lld = t.path("ld.lld");
    make_file_link(bald_bfd_executable(), &lld).unwrap();
    for linker in [bald_bfd_executable(), lld] {
        for threads in ["--threads=1", "--threads=8"] {
            // One address lies inside .text; its numerical coincidence must
            // not turn the absolute alias into a section-relative symbol.
            for value in [0x1000, 0x12345] {
                std::fs::write(&script, format!("fixed = {value};\n")).unwrap();
                let library = t.path("absolute.so");
                link(
                    &t,
                    &linker,
                    &library,
                    &[threads, "-Bsymbolic", script_flag, "--defsym=alias=middle", "--defsym=middle=fixed"],
                );
                // get returns alias+3; compare alias's export separately.
                Command::new(&loader)
                    .arg(&library)
                    .args(["fixed", "alias", "addend"])
                    .checked_as("load pointer to absolute alias");
                for table in ["--dyn-syms", "--syms"] {
                    let symbols = readelf_stdout(&[table, "-W"], &library);
                    for name in ["fixed", "middle", "alias"] {
                        assert_eq!(symbol_section(&symbols, name), "ABS", "{symbols}");
                    }
                }
                let relocations = readelf_stdout(&["-rW"], &library);
                assert!(!relocations.contains("R_X86_64_RELATIVE"), "{relocations}");
            }
        }
    }
}

#[test]
fn implicit_script_expressions_can_read_defsym_alias_chains() {
    let Some(mut t) = host().then(TestDir::new) else { return };
    t.compile(
        "read.s",
        ".text\n.globl get\n.type get,@function\nget: mov pointer(%rip),%rax\n ret\n\
         .data\n.globl data\n.type data,@object\ndata: .long 7\n\
         pointer: .quad through\n.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let script = t.path("read.ld");
    let loader = loader(&t);
    let lld = t.path("ld.lld");
    make_file_link(bald_bfd_executable(), &lld).unwrap();
    for linker in [bald_bfd_executable(), lld] {
        for threads in ["--threads=1", "--threads=8"] {
            for target in ["0x12345", "data", "data - data + 0x12345"] {
                // The read precedes the assignment. Neither an alias nor a
                // forward reference may capture a provisional zero value.
                std::fs::write(&script, format!("through = alias; fixed = {target};\n")).unwrap();
                let library = t.path("read.so");
                link(
                    &t,
                    &linker,
                    &library,
                    &[
                        threads,
                        "-Bsymbolic",
                        script.to_str().unwrap(),
                        "--defsym=alias=middle",
                        "--defsym=middle=fixed",
                    ],
                );
                Command::new(&loader)
                    .arg(&library)
                    .args(["fixed", "through"])
                    .checked_as("load script read through aliases");
                let relocations = readelf_stdout(&["-rW"], &library);
                assert_eq!(relocations.contains("R_X86_64_RELATIVE"), target == "data", "{target}: {relocations}");
                for table in ["--dyn-syms", "--syms"] {
                    let symbols = readelf_stdout(&[table, "-W"], &library);
                    assert_eq!(symbol_section(&symbols, "through"), symbol_section(&symbols, "fixed"), "{symbols}");
                }
            }
        }
    }
}

#[test]
fn implicit_script_alias_dependencies_settle_before_the_layout_pass_limit() {
    let Some(mut t) = host().then(TestDir::new) else { return };
    t.compile(
        "chain.s",
        ".text\n.globl get\n.type get,@function\nget: mov pointer(%rip),%rax\n ret\n\
         .data\npointer: .quad through\n.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let script = write_fixture(t.path("chain.ld"), "through = alias_0; fixed = 0x12345;\n");
    let loader = loader(&t);
    let library = t.path("chain.so");
    for reverse in [false, true] {
        let mut aliases: Vec<_> = (0..64)
            .map(|index| {
                format!(
                    "--defsym=alias_{index}={}",
                    if index == 63 { "fixed".to_owned() } else { format!("alias_{}", index + 1) }
                )
            })
            .collect();
        if reverse {
            aliases.reverse();
        }
        let mut flags = vec!["-Bsymbolic", script.to_str().unwrap()];
        flags.extend(aliases.iter().map(String::as_str));
        link(&t, &bald_bfd_executable(), &library, &flags);
        Command::new(&loader)
            .arg(&library)
            .args(["fixed", "through"])
            .checked_as("load long implicit-script alias dependency");
    }
}

#[test]
fn an_implicit_script_can_override_an_alias_with_a_relative_assignment() {
    let Some(mut t) = host().then(TestDir::new) else { return };
    t.compile(
        "override.s",
        ".text\n.globl get\n.type get,@function\nget: mov pointer(%rip),%rax\n ret\n\
         .data\n.globl data\n.type data,@object\ndata: .long 7\n\
         pointer: .quad alias\n.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let script = write_fixture(t.path("override.ld"), "alias = data; fixed = 0x12345;\n");
    let loader = loader(&t);
    let lld = t.path("ld.lld");
    make_file_link(bald_bfd_executable(), &lld).unwrap();
    for linker in [bald_bfd_executable(), lld] {
        let library = t.path("override.so");
        link(&t, &linker, &library, &["-Bsymbolic", "--defsym=alias=fixed", script.to_str().unwrap()]);
        Command::new(&loader).arg(&library).args(["data", "alias"]).checked_as("load script override of alias");
        for table in ["--dyn-syms", "--syms"] {
            let symbols = readelf_stdout(&[table, "-W"], &library);
            assert_eq!(symbol_section(&symbols, "alias"), symbol_section(&symbols, "data"));
        }
    }
}
