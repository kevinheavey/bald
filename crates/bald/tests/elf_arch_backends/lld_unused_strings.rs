#![cfg(target_os = "linux")]
//! In LLD mode, `--gc-sections` drops the strings that only dropped code used
//! from an image whose script limits its memory.
use crate::support::{assemble, linked};
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_drivers::{CheckedCommand, scratch_dir, uncached_in};
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;

const STRINGS: &str = ".section .rodata.str1.1,\"aMS\",%progbits,1\n";
const MEMORY: &str = "MEMORY { ROM (rwx) : ORIGIN = 0x1000, LENGTH = 4K }\n";
const SECTIONS: &str = "SECTIONS { .text : { *(.text .text.*) } .rodata : { KEEP(*(.table)) *(.rodata*) }\n\
     /DISCARD/ : { *(.eh_frame .ARM.*) } }\n";

const TARGETS: [(&str, &str); 3] =
    [("thumbv7m-none-eabi", "armelf"), ("riscv32", "elf32lriscv"), ("aarch64", "aarch64elf")];

/// The strings of `.rodata`, sorted, and the ones that `.text`'s words name.
fn strings(image: &Path) -> (Vec<String>, Vec<String>) {
    let image = Image::read(image);
    let section = image.expect(".rodata");
    let contents = image.contents(section);
    let text = |bytes: &[u8]| String::from_utf8(bytes.split(|&b| b == 0).next().unwrap().to_vec()).unwrap();
    // The other words are padding.
    let range = section.addr as u32..(section.addr + section.size) as u32;
    let words = image.words(".text").into_iter().filter(|word| range.contains(word));
    let named = words.map(|at| text(&contents[at as usize - section.addr as usize..])).collect();
    let mut all: Vec<String> = contents.split_inclusive(|&b| b == 0).map(text).collect();
    all.sort();
    (all, named)
}

fn run(dir: &Path, mode: &str, emulation: &str, script: &str, more: &[&str], objects: &[&Path]) {
    std::fs::write(dir.join("a.ld"), script).unwrap();
    let mut args = vec!["-m", emulation, "-T", "a.ld", "-e", "_start", "--gc-sections", "-o", "a"];
    args.extend(more);
    args.extend(objects.iter().map(|object| object.to_str().unwrap()));
    if mode == "reference" {
        uncached_in("ld.lld", dir).args(&args).checked_output();
    } else {
        linked(dir, mode, &args);
    }
}

/// A use names its string by a label at its start or inside it, whatever is
/// added, or by the section's symbol and an offset. Only strings of loaded,
/// kept code stay.
#[test]
fn only_strings_in_use_stay() {
    let start = format!(
        ".section .text._start,\"ax\"\n.globl _start\n_start: .word .Lwhole, .Linside + 2, .rodata.str1.1 + 9, .Lshared\n\
         .section .text.dead,\"ax\"\n.globl dead\ndead: .word .Ldead, .Ltwin\n\
         .section .debug_info,\"\",%progbits\n.word .Ldead\n\
         {STRINGS}.Lwhole: .asciz \"whole\"\n.Loffset: .asciz \"offset\"\n.Ldead: .asciz \"only dead code\"\n\
         .Ltwin: .asciz \"twin\"\n.asciz \"no code\"\n.ascii \"in\"\n.Linside: .asciz \"side\"\n.Lshared: .asciz \"shared\"\n"
    );
    let other = format!(
        ".section .text.other,\"ax\"\n.globl other\nother: .word .Ltwin\n.section .table,\"a\"\n.word other\n\
         {STRINGS}.Lshared: .asciz \"shared\"\n.Ltwin: .asciz \"twin\"\n.Lunused: .asciz \"unused\"\n"
    );
    let dir = &scratch_dir();
    for (target, emulation) in TARGETS {
        let objects = [assemble(dir, target, "a", &start), assemble(dir, target, "b", &other)];
        let link = |mode, script: &str, more: &[&str]| {
            run(dir, mode, emulation, script, more, &[&objects[0], &objects[1]]);
            strings(&dir.join("a"))
        };
        let limited = format!("{MEMORY}{SECTIONS}");
        let named = ["whole", "de", "set", "shared", "twin"].map(String::from);
        // The first word of `.rodata` is the table's.
        let table = 4;
        let used = ["inside", "offset", "shared", "twin", "whole"];
        let size = table + used.map(|string| string.len() as u64 + 1).iter().sum::<u64>();
        for level in ["-O1", "-O2"] {
            let (all, found) = link("ld.lld", &limited, &[level]);
            assert_eq!(found, named, "{target} {level}");
            assert!(used.iter().all(|&string| all.iter().any(|s| s == string)), "{target} {level}: {all:?}");
            assert_eq!(Image::read(&dir.join("a")).expect(".rodata").size, size, "{target} {level}: {all:?}");
            if tools_available(&["ld.lld"]) {
                assert_eq!(link("reference", &limited, &[level]), (all, found), "{target} {level}");
            }
        }
        // Without a limit, with room for later edits, and as GNU ld links.
        for (mode, script, more) in [
            ("ld.lld", SECTIONS, &[][..]),
            ("ld.lld", &limited, &["--incremental"]),
            ("ld.lld", &limited, &["--emit-relocs"]),
            ("ld.bfd", &limited, &[]),
        ] {
            let (all, found) = link(mode, script, more);
            assert_eq!(found, named, "{target} {mode} {more:?}");
            assert!(all.iter().any(|string| string == "only dead code"), "{target} {mode} {more:?}: {all:?}");
        }
    }
}

/// At `-O2` a string can be the end of another. The end alone stays where
/// only dropped code used the longer one.
#[test]
fn a_tail_does_not_keep_the_string_it_ended() {
    let source = format!(
        ".section .text._start,\"ax\"\n.globl _start\n_start: .word .Ltail, .Lend, .Llong\n\
         .section .text.dead,\"ax\"\n.globl dead\ndead: .word .Ldead\n\
         {STRINGS}.Ldead: .asciz \"dead tail\"\n.Ltail: .asciz \"tail\"\n.Llong: .asciz \"long end\"\n.Lend: .asciz \"end\"\n"
    );
    let dir = &scratch_dir();
    let object = assemble(dir, "thumbv7m-none-eabi", "a", &source);
    let script = &format!("{MEMORY}{SECTIONS}");
    for (level, kept) in [("-O1", &["end", "long end", "tail"][..]), ("-O2", &["long end", "tail"])] {
        run(dir, "ld.lld", "armelf", script, &[level], &[&object]);
        let (all, named) = strings(&dir.join("a"));
        assert_eq!(
            (&all[..], &named[..]),
            (
                &kept.iter().map(ToString::to_string).collect::<Vec<_>>()[..],
                &["tail", "end", "long end"].map(String::from)[..]
            )
        );
    }
}

/// What keeps a section whole keeps all its strings: `KEEP`, SHF_GNU_RETAIN,
/// or a name that `__start_` symbols can bound. A symbol with a name of its
/// own, which a script or debugger can use, keeps its string.
#[test]
fn a_section_kept_for_itself_stays_whole() {
    let source = ".section .text._start,\"ax\"\n.globl _start\n_start: .word .Lkept, .Lretained, .Lname, .Lplain\n\
         .section .rodata.keep,\"aMS\",%progbits,1\n.Lkept: .asciz \"kept\"\n.asciz \"kept too\"\n\
         .section .rodata.retain,\"aMSR\",%progbits,1\n.Lretained: .asciz \"retained\"\n.asciz \"retained too\"\n\
         .section names,\"aMS\",%progbits,1\n.Lname: .asciz \"name\"\n.asciz \"name too\"\n\
         .section .rodata.plain,\"aMS\",%progbits,1\n$d: .asciz \"dropped\"\n.Lplain: .asciz \"plain\"\n\
         .globl named\nnamed: .asciz \"named\"\n";
    let dir = &scratch_dir();
    let object = assemble(dir, "thumbv7m-none-eabi", "a", source);
    let script = format!(
        "{MEMORY}SECTIONS {{ .text : {{ *(.text .text.*) }}\n\
         .rodata : {{ KEEP(*(.rodata.keep)) *(.rodata.*) *(names) }} alias = named;\n\
         /DISCARD/ : {{ *(.ARM.*) }} }}\n"
    );
    run(dir, "ld.lld", "armelf", &script, &[], &[&object]);
    let (all, named) = strings(&dir.join("a"));
    assert_eq!(named, ["kept", "retained", "name", "plain"]);
    assert_eq!(all, ["kept", "kept too", "name", "name too", "named", "plain", "retained", "retained too"]);
    let image = Image::read(&dir.join("a"));
    assert_eq!(image.symbol("alias"), image.symbol("named"));
}

/// Wide strings and numbers are collected like bytes.
#[test]
fn wide_strings_and_constants() {
    let source = ".section .text._start,\"ax\"\n.globl _start\n_start: .word .Lwide + 4, .rodata.cst8 + 12\n\
         .section .rodata.str2.2,\"aMS\",%progbits,2\n.short 'x', 0\n.Lwide: .short 'a', 'b', 'c', 0\n\
         .section .rodata.cst8,\"aM\",%progbits,8\n.word 1, 2, 3, 4, 5, 6\n";
    let dir = &scratch_dir();
    let object = assemble(dir, "thumbv7m-none-eabi", "a", source);
    run(dir, "ld.lld", "armelf", &format!("{MEMORY}{SECTIONS}"), &[], &[&object]);
    let image = Image::read(&dir.join("a"));
    let rodata = image.expect(".rodata");
    let at =
        |word: usize| &image.contents(rodata)[(u64::from(image.words(".text")[word]) - rodata.addr) as usize..][..4];
    assert_eq!((rodata.size, at(0), at(1)), (16, &b"c\0\0\0"[..], &4u32.to_le_bytes()[..]));
}

/// The strings of dropped code can be what does not fit.
#[test]
fn an_image_fits_without_unused_strings() {
    skip_unless!(tools_available(&["ld.lld"]));
    let dead = "unused ".repeat(1000);
    let source = format!(
        ".section .text._start,\"ax\"\n.globl _start\n_start: .word .Lused\n\
         .section .text.dead,\"ax\"\n.globl dead\ndead: .word .Ldead\n\
         {STRINGS}.Lused: .asciz \"used\"\n.Ldead: .asciz \"{dead}\"\n"
    );
    let dir = &scratch_dir();
    let object = assemble(dir, "thumbv7m-none-eabi", "a", &source);
    let script = "MEMORY { ROM : ORIGIN = 0x1000, LENGTH = 16 }\n\
         SECTIONS { .text : { *(.text .text.*) } > ROM .rodata : { *(.rodata*) } > ROM /DISCARD/ : { *(.ARM.*) } }\n";
    for mode in ["reference", "ld.lld"] {
        run(dir, mode, "armelf", script, &[], &[&object]);
        assert_eq!(strings(&dir.join("a")), (vec!["used".to_owned()], vec!["used".to_owned()]), "{mode}");
    }
}
