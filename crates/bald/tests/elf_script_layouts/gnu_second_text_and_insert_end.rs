#![cfg(target_os = "linux")]
use crate::support::{gas, nm_values, readelf};
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(dir: &Path, script: &str, args: &[&str], object: &Path) -> PathBuf {
    std::fs::write(dir.join("t.ld"), script).unwrap();
    let image = dir.join("t");
    let out = uncached(bald_as(dir, "ld.bfd"))
        .args(["-flavor", "ld.bfd"])
        .args(args)
        .arg(object)
        .arg("-T")
        .arg(dir.join("t.ld"))
        .output_file(&image)
        .output()
        .unwrap();
    assert!(out.status.success(), "{script}: {}", String::from_utf8_lossy(&out.stderr));
    image
}

/// GNU ld makes only the first `.text` statement its read-only special
/// section: a later `.text` statement is an ordinary one, writable for
/// writable inputs, and the program that stores to them runs.
#[test]
fn a_second_text_statement_keeps_its_inputs_write_permission() {
    let t = TestDir::new();
    let object = gas(
        t.path("").as_path(),
        "w",
        ".text\n.globl _start\n_start:\n movl $7, data1(%rip)\n mov $60, %eax\n xor %edi, %edi\n syscall\n\
         .data\n.globl data1\ndata1: .long 5\n",
    );
    let script = "SECTIONS { . = 0x400000; .text : { *(.text*) } . = ALIGN(0x1000); .text : { *(.data*) } \
                  /DISCARD/ : { *(.note*) } }\n";
    let image = link(t.path("").as_path(), script, &[], &object);
    let headers = readelf(&["-SW"], &image);
    let flags: Vec<&str> = headers
        .lines()
        .filter(|line| line.contains(" .text "))
        .map(|line| line.split_whitespace().rev().nth(3).unwrap())
        .collect();
    assert_eq!(flags, ["AX", "WA"], "{headers}");
    let run = Command::new(&image).output().unwrap();
    assert_eq!(run.status.code(), Some(0), "{headers}");
}

/// A script spliced in by INSERT that reads `_end` before the default
/// script assigns it reads the value the image's `_end` has, aligned to
/// the word as the default script aligns it, with or without a `.bss`.
#[test]
fn an_inserted_read_of_end_is_the_images_end() {
    let t = TestDir::new();
    let dir = t.path("");
    for bss in ["", ".bss\n.zero 5\n"] {
        let object =
            gas(&dir, "q", &format!(".text\n.globl _start\n_start: ret\n.data\nt: .quad 0\nc: .byte 1\n{bss}"));
        for args in [&[][..], &["-pie"]] {
            for place in [".text", ".data", ".bss"] {
                let script = format!("SECTIONS {{ s_end = _end; }} INSERT AFTER {place};\n");
                let image = link(&dir, &script, args, &object);
                let symbols = readelf(&["-sW"], &image);
                let value = |name: &str| {
                    let line = symbols.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap();
                    line.split_whitespace().nth(1).unwrap().to_owned()
                };
                assert_eq!(value("s_end"), value("_end"), "{script} {args:?} bss={bss:?}");
                assert_eq!(u64::from_str_radix(&value("_end"), 16).unwrap() % 8, 0, "{script}");
            }
        }
    }
}

/// An INSERT group before the first writable section that only advances `.`
/// moves that section once: the two moved each other without end, and the link
/// was refused. The program writes its data, which RELRO must leave alone.
#[test]
fn an_inserted_step_moves_the_first_writable_section_once() {
    let t = TestDir::new();
    let dir = t.path("");
    for array in ["", ".section .init_array,\"aw\"\n.quad 1\n"] {
        let object = gas(
            &dir,
            "s",
            &format!(
                ".text\n.globl _start\n_start: movl $7, d(%rip)\n mov $60, %eax\n xor %edi, %edi\n syscall\n\
                 {array}.data\nd: .quad 1\n"
            ),
        );
        for place in ["BEFORE .data", "BEFORE .init_array", "AFTER .tdata"] {
            for (steps, least) in
                [(". = . + 0x100;", 0x100), (". += 0x40; . = ALIGN(8);", 0x40), (". += 0x2000;", 0x2000)]
            {
                let script = format!("SECTIONS {{ before = .; {steps} after = .; }} INSERT {place};\n");
                let image = link(&dir, &script, &[], &object);
                let symbols = nm_values(&image);
                let value = |name: &str| symbols.iter().find(|(symbol, _)| symbol == name).unwrap().1;
                let next = if array.is_empty() || place == "BEFORE .data" { ".data" } else { ".init_array" };
                let table = readelf(&["-SW"], &image);
                let line = table.lines().find(|line| line.contains(&format!(" {next} "))).unwrap();
                let address = line.split_whitespace().rev().nth(7).unwrap();
                let address = u64::from_str_radix(address, 16).unwrap();
                assert_eq!(value("after"), address, "{script}{table}");
                assert_eq!(value("after") - value("before"), least, "{script}{table}");
                assert_eq!(Command::new(&image).output().unwrap().status.code(), Some(0), "{script}{table}");
            }
        }
    }
}

/// A section inserted among RELRO's places that only moves `.` protects
/// nothing: layout counted a PT_GNU_RELRO that is not written, and the link
/// ended in an internal error.
#[test]
fn an_inserted_reserve_alone_needs_no_relro() {
    let t = TestDir::new();
    let dir = t.path("");
    let object = gas(
        &dir,
        "r",
        ".text\n.globl _start\n_start: ret\n.section .rodata,\"a\"\n.ascii \"abc\"\n.data\nd: .quad 1\n",
    );
    let script = "SECTIONS { .reserve : AT(.) { . = ALIGN(64); } } INSERT AFTER .tdata;\n";
    let image = link(&dir, script, &[], &object);
    let headers = readelf(&["-lW"], &image);
    assert!(headers.contains(".reserve") && !headers.contains("GNU_RELRO"), "{headers}");
}
