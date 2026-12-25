#![cfg(target_os = "linux")]
//! `--defsym x=_edata+0` against `--defsym x=_edata`. GNU ld's default script
//! starts the data segment a page behind the code even in a program without
//! writable file contents, and `_edata`, `__bss_start` and an `_end` without
//! `.bss` lie there.
use crate::support::nm_values;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, scratch_dir};
use std::path::Path;
use std::process::Command;

/// The value of `x` in a link with the option `defsym`.
fn value(dir: &Path, args: &[&str], defsym: &str) -> u64 {
    let exe = dir.join("exe");
    let mut link = Command::new(bald_as(dir, "ld.bfd"));
    link.current_dir(dir).env("BALD_CACHE", "0").args(args).args([defsym, "a.o", "-o"]).arg(&exe).checked_output();
    symbol(&exe, "x")
}

fn symbol(exe: &Path, wanted: &str) -> u64 {
    nm_values(exe).into_iter().find(|(name, _)| name == wanted).unwrap().1
}

#[test]
fn expressions_see_the_empty_data_segment() {
    let dir = &scratch_dir();
    let common = ["_edata", "edata", "_end", "__bss_start"];
    let riscv =
        ["_edata", "_end", "__bss_start", "__DATA_BEGIN__", "__SDATA_BEGIN__", "__BSS_END__", "__global_pointer$"];
    let targets: [(&str, &str, &[&str]); 4] = [
        ("x86_64-linux-gnu-as", "elf_x86_64", &common),
        ("riscv64-linux-gnu-as", "elf64lriscv", &riscv),
        ("aarch64-linux-gnu-as", "aarch64linux", &common),
        ("powerpc64le-linux-gnu-as", "elf64lppc", &common),
    ];
    let bodies = [
        "",
        ".bss\n.space 13\n",
        ".section .rodata,\"a\"\n.space 5\n",
        ".section .rodata,\"a\"\n.space 5\n.bss\n.balign 64\n.space 13\n",
        ".section .init_array,\"aw\"\n.dc.a 0\n",
        ".section .sbss,\"aw\",@nobits\n.space 24\n",
        ".data\n.space 3\n",
    ];
    for (assembler, emulation, names) in targets {
        if Command::new(assembler).arg("--version").output().is_err() {
            eprintln!("skipping: no {assembler}");
            continue;
        }
        for body in bodies {
            std::fs::write(dir.join("a.s"), format!(".globl _start\n_start: .long 0\n{body}")).unwrap();
            Command::new(assembler).current_dir(dir).args(["a.s", "-o", "a.o"]).checked_output();
            for mode in [&[][..], &["-pie"], &["-shared"], &["-z", "separate-code"]] {
                let args = [&["-m", emulation], mode].concat();
                for name in names {
                    if mode == ["-shared"]
                        && ["__global_pointer$", "__DATA_BEGIN__", "__SDATA_BEGIN__", "__BSS_END__"].contains(name)
                    {
                        continue;
                    }
                    // One link: an expression can add a program header, which moves the code.
                    let alias = format!("--defsym=y={name}");
                    let expression = value(dir, &[&args[..], &[&alias]].concat(), &format!("--defsym=x={name}+0"));
                    let alias = symbol(&dir.join("exe"), "y");
                    assert_eq!(expression, alias, "{name} for {emulation} {mode:?} {body:?}");
                }
            }
        }
    }
}

/// The values GNU ld 2.42 gives: the code ends at 0x100b2, and the next page
/// keeps the offset.
#[test]
fn empty_data_starts_a_page_behind_riscv_code() {
    let dir = &scratch_dir();
    if Command::new("riscv64-linux-gnu-as").arg("--version").output().is_err() {
        eprintln!("skipping: no riscv64-linux-gnu-as");
        return;
    }
    std::fs::write(dir.join("a.s"), ".globl _start\n_start: ret\n").unwrap();
    Command::new("riscv64-linux-gnu-as").current_dir(dir).args(["-march=rv64gc", "a.s", "-o", "a.o"]).checked_output();
    let args = ["-m", "elf64lriscv"];
    let start = value(dir, &args, "--defsym=x=_start+0");
    assert_eq!(value(dir, &args, "--defsym=x=_edata+0"), start + 2 + 0x1000);
    assert_eq!(value(dir, &args, "--defsym=x=_end+0"), (start + 2 + 0x1000).next_multiple_of(8));
}

/// Data placed below the code still ends the image.
#[test]
fn bounds_follow_the_section_order_not_the_addresses() {
    let dir = &scratch_dir();
    if Command::new("riscv64-linux-gnu-as").arg("--version").output().is_err() {
        eprintln!("skipping: no riscv64-linux-gnu-as");
        return;
    }
    std::fs::write(dir.join("a.s"), ".globl _start\n_start: ret\n.data\n.quad 1\n.bss\n.space 8\n").unwrap();
    Command::new("riscv64-linux-gnu-as").current_dir(dir).args(["a.s", "-o", "a.o"]).checked_output();
    let args = ["-m", "elf64lriscv", "-Ttext=0x800000", "-Tdata=0x400000"];
    assert_eq!(value(dir, &args, "--defsym=x=_edata+0"), 0x400008);
    assert_eq!(value(dir, &args, "--defsym=x=_end+0"), 0x400010);
}

/// `-Tbss` moves `.bss` alone: `__bss_start` stays behind the data, and an
/// expression saw the address of `.bss` instead.
#[test]
fn an_expression_sees_bss_start_behind_the_data_with_tbss() {
    let dir = &scratch_dir();
    std::fs::write(dir.join("a.s"), ".globl _start\n_start: nop\n.data\n.long 1\n.bss\n.space 16\n").unwrap();
    Command::new("as").current_dir(dir).args(["a.s", "-o", "a.o"]).checked_output();
    let args = ["-m", "elf_x86_64", "-Tbss=0x500000"];
    let start = value(dir, &args, "--defsym=x=__bss_start");
    assert_eq!(start, symbol(&dir.join("exe"), "_edata"));
    assert_ne!(start, 0x500000);
    for name in ["__bss_start", "_edata", "_end"] {
        let expression = value(dir, &args, &format!("--defsym=x={name}+0"));
        assert_eq!(expression, symbol(&dir.join("exe"), name), "{name}");
    }
}

/// GNU ld aligns `__bss_start` like a `.bss` that `-Tbss` moves away or that
/// is empty, and sets `_edata` before a `.bss` with bytes. The values of an
/// expression did not follow these rules, unlike the names themselves.
#[test]
fn expressions_see_the_names_around_an_unusual_bss() {
    let dir = &scratch_dir();
    let placed = "-Tbss=0x500000";
    for (option, body, [data, bss, end]) in [
        (placed, ".data\n.quad 1\n.bss\n.balign 64\n.zero 8\n", [0x402008, 0x402040, 0x500008]),
        (placed, ".data\n.quad 1\n.bss\n.balign 64\n", [0x402008, 0x402040, 0x402040]),
        ("-static", ".data\n.quad 1\n.bss\n.balign 64\n", [0x402008, 0x402040, 0x402040]),
        ("-static", ".data\n.quad 1\n.section .bss.x,\"aw\",@progbits\n.quad 2\n", [0x402008, 0x402008, 0x402010]),
        (placed, ".section .bss.x,\"aw\",@progbits\n.quad 2\n", [0x402000, 0x402000, 0x500008]),
        // Data below the RELRO sections.
        ("-Tdata=0x300000", ".data\n.quad 1\n.section .init_array,\"aw\"\n.quad 1\n", [0x300008; 3]),
    ] {
        std::fs::write(dir.join("a.s"), format!(".globl _start\n_start: nop\n{body}")).unwrap();
        Command::new("as").current_dir(dir).args(["a.s", "-o", "a.o"]).checked_output();
        for (name, expected) in [("_edata", data), ("__bss_start", bss), ("_end", end)] {
            let args = ["-m", "elf_x86_64", option];
            let expression = value(dir, &args, &format!("--defsym=x={name}+0"));
            let names = (symbol(&dir.join("exe"), name), expression);
            assert_eq!(names, (expected, expected), "{name} {option} {body}");
        }
    }
}

/// GNU ld's `_edata` and `__bss_start` where `.sbss` holds the only zeros:
/// behind it on ppc64, whose script has `.sbss` ahead of `.data`, and at it
/// elsewhere. A writable note ahead of the code is not the data's start.
#[test]
fn bounds_meet_small_zeros_without_data() {
    let dir = &scratch_dir();
    let exe = dir.join("exe");
    for (assembler, emulation) in [
        ("aarch64-linux-gnu-as", "aarch64linux"),
        ("riscv64-linux-gnu-as", "elf64lriscv"),
        ("s390x-linux-gnu-as", "elf64_s390"),
        ("powerpc64le-linux-gnu-as", "elf64lppc"),
    ] {
        if Command::new(assembler).arg("--version").output().is_err() {
            eprintln!("skipping: no {assembler}");
            continue;
        }
        for note in ["", ".section .n,\"aw\",@note\n.long 0, 0, 0\n"] {
            let source = format!(
                ".globl _start\n_start: .long 0\n{note}.section .sbss,\"aw\",@nobits\n.globl zeros\nzeros: .space 8\n"
            );
            std::fs::write(dir.join("a.s"), source).unwrap();
            Command::new(assembler).current_dir(dir).args(["a.s", "-o", "a.o"]).checked_output();
            for name in ["_edata", "__bss_start"] {
                let expression = value(dir, &["-m", emulation], &format!("--defsym=x={name}+0"));
                let start = symbol(&exe, "zeros") + if emulation == "elf64lppc" { 8 } else { 0 };
                assert_eq!(symbol(&exe, name), start, "{emulation} {name} {note}");
                assert_eq!(expression, start, "{emulation} {name}+0 {note}");
                assert!(start <= symbol(&exe, "_end"), "{emulation} {note}");
            }
        }
    }
}

/// GNU ld starts an empty data segment at the start of the page behind an
/// image with `.eh_frame` or another section of exceptions, whatever the
/// image's end, if RELRO is on. Without RELRO, and behind other read-only
/// data, the start keeps the end's offset in its page.
#[test]
fn an_empty_data_segment_behind_exception_tables_starts_a_page() {
    let dir = &scratch_dir();
    let exe = dir.join("exe");
    let cfi = ".cfi_startproc\nnop\n.cfi_endproc\n";
    let table = ".section .gcc_except_table,\"a\"\n.space 5\n";
    let rodata = ".section .rodata,\"a\"\n.space 5\n";
    let bss = ".bss\n.balign 32\n";
    for (flag, emulation) in [("--64", "elf_x86_64"), ("--32", "elf_i386")] {
        for (body, whole_page) in [
            (cfi.to_string(), true),
            (format!("{cfi}{rodata}"), true),
            (format!("{cfi}{bss}"), true),
            (table.to_string(), true),
            (rodata.to_string(), false),
        ] {
            std::fs::write(dir.join("a.s"), format!(".globl _start\n_start: nop\n{body}")).unwrap();
            Command::new("as").current_dir(dir).args([flag, "a.s", "-o", "a.o"]).checked_output();
            for (options, whole_page) in [
                (&["-static"][..], whole_page),
                (&["-static", "-z", "now"], whole_page),
                (&["-static", "-z", "noseparate-code"], whole_page),
                (&["-static", "-z", "max-page-size=0x10000"], whole_page),
                (&["-static", "-Tdata=0x500000"], whole_page),
                (&["-static", "-z", "norelro"], false),
            ] {
                let args = [&["-m", emulation], options].concat();
                let expression = value(dir, &args, "--defsym=x=_edata+0");
                let context = format!("{emulation} {options:?} {body}");
                let edata = symbol(&exe, "_edata");
                assert_eq!(expression, edata, "{context}");
                assert_eq!(edata.is_multiple_of(0x1000), whole_page, "{context} {edata:#x}");
                if whole_page {
                    assert_eq!([symbol(&exe, "__bss_start"), symbol(&exe, "_end")], [edata; 2], "{context}");
                }
            }
        }
    }
}
