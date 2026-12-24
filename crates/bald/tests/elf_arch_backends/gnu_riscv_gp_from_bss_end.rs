#![cfg(target_os = "linux")]
//! GNU's RISC-V script sets `__global_pointer$` to `MIN(__SDATA_BEGIN__ + 0x800,
//! MAX(__DATA_BEGIN__ + 0x800, __BSS_END__ - 0x800))`, where `__BSS_END__` is
//! word-aligned.
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::bald_ld;
use std::process::Command;

fn symbol(image: &std::path::Path, name: &str) -> u64 {
    let output = Command::new("nm").arg(image).output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    let line = text.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap_or_else(|| panic!("{text}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

#[test]
fn gp_is_measured_from_the_aligned_bss_end() {
    if Command::new("riscv64-linux-gnu-as").arg("--version").output().is_err() {
        eprintln!("skipping: riscv64-linux-gnu-as is not available");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = |name: &str| dir.path().join(name);
    std::fs::write(path("gp.s"), ".globl _start\n_start: ret\n.data\n.space 5001\n").unwrap();
    let status = Command::new("riscv64-linux-gnu-as").input_output(path("gp.s"), path("gp.o")).status().unwrap();
    assert!(status.success());
    bald_ld().args(["-flavor", "ld.bfd"]).input_output(path("gp.o"), path("gp")).checked_output();
    let exe = path("gp");
    let (edata, bss_end) = (symbol(&exe, "_edata"), symbol(&exe, "__BSS_END__"));
    assert_ne!(edata % 8, 0);
    assert_eq!(bss_end, edata.next_multiple_of(8));
    assert_eq!(symbol(&exe, "__global_pointer$"), bss_end - 0x800);
}

/// `--defsym x=__global_pointer$+4` reads the value the linker gives the
/// symbol, though no object names it, as a plain alias of it always could.
/// GNU ld's script defines the bounds beside it the same way.
#[test]
fn defsym_expressions_read_the_small_data_names() {
    if Command::new("riscv64-linux-gnu-as").arg("--version").output().is_err() {
        eprintln!("skipping: no riscv64-linux-gnu-as");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = |name: &str| dir.path().join(name);
    // The assembler adds an empty `.data`, which the `.bss` case drops.
    let bss_only = ".bss\n.space 13\n";
    let sources =
        [".data\n.space 5001\n", ".section .sdata,\"aw\"\n.space 9\n.data\n.space 24\n.bss\n.space 5003\n", bss_only];
    for (march, abi, emulation) in [("rv64gc", "lp64d", "elf64lriscv"), ("rv32gc", "ilp32d", "elf32lriscv")] {
        for data in sources {
            // The second object names the symbols, so a link with it has them in its table.
            std::fs::write(path("a.s"), format!(".globl _start\n_start: ret\n{data}")).unwrap();
            std::fs::write(
                path("b.s"),
                ".section .note.x,\"\"\n.word __global_pointer$, __DATA_BEGIN__, __SDATA_BEGIN__, __BSS_END__\n",
            )
            .unwrap();
            for name in ["a", "b"] {
                Command::new("riscv64-linux-gnu-as")
                    .args([format!("-march={march}"), format!("-mabi={abi}")])
                    .input_output(path(&format!("{name}.s")), path(&format!("{name}.o")))
                    .checked_output();
                if data == bss_only {
                    Command::new("riscv64-linux-gnu-objcopy")
                        .arg("--remove-section=.data")
                        .arg(path(&format!("{name}.o")))
                        .checked_output();
                }
            }
            for name in ["__global_pointer$", "__DATA_BEGIN__", "__SDATA_BEGIN__", "__BSS_END__"] {
                let link = |flags: &[&str], output: &str| {
                    let mut command = bald_ld();
                    command.args(flags).args(["-m", emulation]).arg(format!("--defsym=x={name}+4"));
                    command.input_output(path("a.o"), path(output));
                    command
                };
                let mut named = link(&["-flavor", "ld.bfd"], "named");
                named.arg(path("b.o")).checked_output();
                assert_eq!(symbol(&path("named"), "x"), symbol(&path("named"), name) + 4, "{name} {data}");
                link(&["-flavor", "ld.bfd"], "alone").checked_output();
                assert_eq!(symbol(&path("alone"), "x"), symbol(&path("named"), "x"), "{name} {data}");
                // No shared library has them.
                let shared = link(&["-flavor", "ld.bfd", "-shared"], "shared").output().unwrap();
                assert!(!shared.status.success(), "{name}");
            }
            let mut lld = bald_ld();
            lld.args(["-flavor", "ld.lld", "-m", emulation, "--defsym=x=__global_pointer$+4"]);
            lld.input_output(path("a.o"), path("lld")).arg(path("b.o"));
            lld.arg("--unresolved-symbols=ignore-all").checked_output();
            assert_eq!(symbol(&path("lld"), "x"), symbol(&path("lld"), "__global_pointer$") + 4, "{data}");
        }
    }
}

/// GNU ld's script for these targets puts `.sbss` behind `__bss_start`. An
/// expression read `.bss`'s start instead, past the small zeroed data.
#[test]
fn defsym_expressions_start_bss_at_the_small_section() {
    for (assembler, flags, emulation) in [
        ("riscv64-linux-gnu-as", &[][..], "elf64lriscv"),
        ("riscv64-linux-gnu-as", &["-march=rv32gc", "-mabi=ilp32d"], "elf32lriscv"),
        ("loongarch64-linux-gnu-as", &[], "elf64loongarch"),
        ("powerpc-linux-gnu-as", &[], "elf32ppclinux"),
    ] {
        if Command::new(assembler).arg("--version").output().is_err() {
            eprintln!("skipping: no {assembler}");
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let path = |name: &str| dir.path().join(name);
        let source = ".globl _start\n_start:\n.data\n.long 1\n\
                      .section .sbss,\"aw\",%nobits\n.globl small\nsmall: .space 40\n.bss\n.space 13\n";
        std::fs::write(path("a.s"), source).unwrap();
        Command::new(assembler).args(flags).input_output(path("a.s"), path("a.o")).checked_output();
        bald_ld()
            .args(["-flavor", "ld.bfd", "-m", emulation, "--defsym=x=__bss_start+4", "--defsym=alias=__bss_start"])
            .input_output(path("a.o"), path("exe"))
            .checked_output();
        let small = symbol(&path("exe"), "small");
        assert_eq!(symbol(&path("exe"), "alias"), small, "{emulation}");
        assert_eq!(symbol(&path("exe"), "x"), small + 4, "{emulation}");
        // A script that adds to the default one measures the same range.
        let script = "SECTIONS { .mine : { *(.mine) } } INSERT AFTER .data;\nlength = _end - __bss_start;\n";
        std::fs::write(path("insert.ld"), script).unwrap();
        bald_ld()
            .args(["-flavor", "ld.bfd", "-m", emulation, "-T"])
            .arg(path("insert.ld"))
            .input_output(path("a.o"), path("inserted"))
            .checked_output();
        let length = symbol(&path("inserted"), "_end") - symbol(&path("inserted"), "small");
        assert_eq!(symbol(&path("inserted"), "length"), length, "{emulation}");
    }
}

/// The markers other targets' GNU scripts add, read by an expression.
#[test]
fn defsym_expressions_read_the_target_markers() {
    let arm = ["__bss_start__", "__bss_end__", "_bss_end__", "__end__", "__data_start", "__tdata_start"];
    for (assembler, emulation, names) in [
        ("aarch64-linux-gnu-as", "aarch64linux", &arm[..]),
        ("arm-linux-gnueabihf-as", "armelf_linux_eabi", &arm),
        ("powerpc-linux-gnu-as", "elf32ppclinux", &["__sbss_start", "___sbss_end", "__tdata_start"]),
        ("loongarch64-linux-gnu-as", "elf64loongarch", &["__tdata_start"]),
    ] {
        if Command::new(assembler).arg("--version").output().is_err() {
            eprintln!("skipping: no {assembler}");
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let path = |name: &str| dir.path().join(name);
        let source = ".globl _start\n_start:\n.data\n.long 1\n.section .tdata,\"awT\",%progbits\n.long 2\n\
                      .section .sbss,\"aw\",%nobits\n.space 40\n.bss\n.space 13\n";
        std::fs::write(path("a.s"), source).unwrap();
        Command::new(assembler).input_output(path("a.s"), path("a.o")).checked_output();
        for name in names {
            bald_ld()
                .args(["-flavor", "ld.bfd", "-m", emulation])
                .args([format!("--defsym=x={name}+4"), format!("--defsym=alias={name}")])
                .input_output(path("a.o"), path("exe"))
                .checked_output();
            assert_eq!(symbol(&path("exe"), "x"), symbol(&path("exe"), "alias") + 4, "{emulation} {name}");
        }
    }
}

/// GNU ld rounds the end of `.bss` up to a word only if `.bss` holds
/// something. Beside `.sbss` an empty one ends right behind `.data`.
#[test]
fn an_empty_bss_ends_unpadded_in_expressions() {
    for (triple, emulation) in [("aarch64-linux-gnu", "aarch64linux"), ("arm-linux-gnueabihf", "armelf_linux_eabi")] {
        if Command::new(format!("{triple}-as")).arg("--version").output().is_err() {
            eprintln!("skipping: no {triple}-as");
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let path = |name: &str| dir.path().join(name);
        let source = ".globl _start\n_start: nop\n.data\n.space 5\n.globl data_end\ndata_end:\n\
                      .section .sbss,\"aw\",%nobits\n.balign 16\n.space 20\n";
        std::fs::write(path("a.s"), source).unwrap();
        Command::new(format!("{triple}-as")).input_output(path("a.s"), path("a.o")).checked_output();
        for name in ["__bss_end__", "_bss_end__"] {
            bald_ld()
                .args(["-flavor", "ld.bfd", "-m", emulation])
                .args([format!("--defsym=x={name}+4"), format!("--defsym=alias={name}")])
                .input_output(path("a.o"), path("exe"))
                .checked_output();
            let end = symbol(&path("exe"), "data_end");
            assert_eq!(symbol(&path("exe"), "alias"), end, "{emulation} {name}");
            assert_eq!(symbol(&path("exe"), "x"), end + 4, "{emulation} {name}");
        }
    }
}

/// Without `.data` its start is the next writable section's, `.bss` at the
/// last. Any script beside the default one used to give the image base.
#[test]
fn data_start_without_data_is_the_next_writable_section() {
    for (triple, emulation, name) in [
        ("riscv64-linux-gnu", "elf64lriscv", "__DATA_BEGIN__"),
        ("aarch64-linux-gnu", "aarch64linux", "__data_start"),
        ("arm-linux-gnueabihf", "armelf_linux_eabi", "__data_start"),
    ] {
        if Command::new(format!("{triple}-as")).arg("--version").output().is_err() {
            eprintln!("skipping: no {triple}-as");
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let path = |name: &str| dir.path().join(name);
        std::fs::write(path("assign.ld"), "five = 5;\n").unwrap();
        std::fs::write(path("insert.ld"), "SECTIONS { .mine : { *(.mine) } } INSERT AFTER .text;\n").unwrap();
        for section in [".bss", ".section .data1,\"aw\"", ".section .sdata,\"aw\"", ".section .other,\"aw\""] {
            let source = format!(
                ".globl _start\n_start: nop\n.section .note.x,\"\"\n.word {name}\n.weak __global_pointer$\n.word __global_pointer$\n\
                 {section}\n.globl first\nfirst: .space 40\n.bss\n.space 13\n"
            );
            std::fs::write(path("a.s"), source).unwrap();
            Command::new(format!("{triple}-as")).input_output(path("a.s"), path("a.o")).checked_output();
            Command::new(format!("{triple}-objcopy")).arg("--remove-section=.data").arg(path("a.o")).checked_output();
            for script in [&[][..], &["assign.ld"], &["-T", "insert.ld"], &["--defsym=four=4+(_end-_end)"]] {
                let mut link = bald_ld();
                link.current_dir(dir.path()).args(["-flavor", "ld.bfd", "-m", emulation]);
                link.args(["a.o", "-o", "exe"]).args(script).checked_output();
                let start = symbol(&path("exe"), name);
                assert_eq!(start, symbol(&path("exe"), "first"), "{emulation} {section} {script:?}");
                if name == "__DATA_BEGIN__" {
                    // GNU ld's __global_pointer$ never passes that start by more.
                    assert_eq!(symbol(&path("exe"), "__global_pointer$"), start + 0x800, "{section} {script:?}");
                }
            }
        }
    }
}
