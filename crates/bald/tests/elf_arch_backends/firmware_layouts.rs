#![cfg(target_os = "linux")]
//! What microcontroller projects' own link steps rely on.
use crate::support::{assemble, link, linked};
use bald_test_support_base::elf_tools::{read_at_va, tools_available};
use bald_test_support_drivers::{CheckedCommand, scratch_dir, uncached_in};
use bald_test_support_elf::elf_script::load_segments;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;

const CANTUNWIND: u32 = 1;

/// Check that the unwinder's search of `.ARM.exidx` finds each function's own
/// description: its inline word, CANTUNWIND, or `None` for a record of its own.
/// Returns the number of rows.
fn check_unwind_table(image: &Path, functions: &[(&str, Option<u32>)]) -> usize {
    let image = Image::read(image);
    let table = image.expect(".ARM.exidx");
    let start = table.addr as u32;
    let rows: Vec<(u32, u32)> = image
        .words(".ARM.exidx")
        .chunks(2)
        .enumerate()
        .map(|(row, words)| {
            let place = start + 8 * row as u32;
            // PREL31: sign-extend the low 31 bits.
            (place.wrapping_add((((words[0] << 1) as i32) >> 1) as u32), words[1])
        })
        .collect();
    assert!(rows.is_sorted_by(|a, b| a.0 < b.0), "{rows:x?}");
    for &(name, description) in functions {
        let address = image.symbol(name) as u32 & !1;
        let row = rows.partition_point(|&(function, _)| function <= address).checked_sub(1);
        let found = rows[row.unwrap_or_else(|| panic!("{name} at {address:#x} has no row: {rows:x?}"))].1;
        match description {
            Some(word) => assert_eq!(found, word, "{name} at {address:#x}: {rows:x?}"),
            None => assert!(found != CANTUNWIND && found >> 31 == 0, "{name} at {address:#x}: {rows:x?}"),
        }
    }
    rows.len()
}

fn function(name: &str, section: &str, unwind: &str) -> String {
    format!(
        ".section {section},\"ax\",%progbits\n.globl {name}\n.type {name}, %function\n.thumb_func\n{name}:\n\
         .fnstart\n bx lr\n nop\n{unwind}\n.fnend\n"
    )
}

/// With `-ffunction-sections`, a script that names only `*(.text)` leaves
/// each function an output section of its own. GNU ld still merges equal rows
/// across them, and flash sizes count on it.
#[test]
fn exidx_rows_merge_across_output_sections() {
    let dir = &scratch_dir();
    let names: Vec<String> = (0..32).map(|i| format!("f{i}")).collect();
    let mut source = ".syntax unified\n.text\n.globl _start\n_start: .word 0\n".to_owned();
    source.extend(names.iter().map(|name| function(name, &format!(".text.{name}"), ".cantunwind")));
    let object = assemble(dir, "thumbv7m-none-eabi", "a", &source);
    // Room for the code and one row.
    std::fs::write(
        dir.join("a.ld"),
        "MEMORY { FLASH (rx) : ORIGIN = 0, LENGTH = 140 }\n\
         SECTIONS { .text : { *(.text) } > FLASH .ARM.exidx : { *(.ARM.exidx*) } > FLASH }\n",
    )
    .unwrap();
    linked(dir, "ld", &["-m", "armelf", "-T", "a.ld", object.to_str().unwrap(), "-o", "a"]);
    let functions: Vec<_> = names.iter().map(|name| (name.as_str(), Some(CANTUNWIND))).collect();
    assert_eq!(check_unwind_table(&dir.join("a"), &functions), 1);
}

/// One row with a record in `.ARM.extab` keeps the others of its input
/// section from merging no more than in GNU ld.
#[test]
fn exidx_rows_merge_around_one_with_a_record() {
    let dir = &scratch_dir();
    let names: Vec<String> = (0..60).map(|i| format!("f{i}")).collect();
    let mut source =
        ".syntax unified\n.globl __aeabi_unwind_cpp_pr1\n__aeabi_unwind_cpp_pr1 = 0\n.text\n.globl _start\n_start: .word 0\n".to_owned();
    for (i, name) in names.iter().enumerate() {
        source += &function(name, ".text", ".cantunwind");
        if i == 30 {
            source += &function("own", ".text", ".personalityindex 1\n.save {r4, lr}\n.handlerdata\n.word 0");
        }
    }
    let object = assemble(dir, "thumbv7m-none-eabi", "a", &source);
    std::fs::write(
        dir.join("a.ld"),
        "SECTIONS { .text : { *(.text) } .ARM.extab : { *(.ARM.extab*) } .ARM.exidx : { *(.ARM.exidx*) } }\n",
    )
    .unwrap();
    linked(dir, "ld", &["-m", "armelf", "-T", "a.ld", object.to_str().unwrap(), "-o", "a"]);
    let mut functions: Vec<_> = names.iter().map(|name| (name.as_str(), Some(CANTUNWIND))).collect();
    functions.push(("own", None));
    assert_eq!(check_unwind_table(&dir.join("a"), &functions), 3);
}

/// Code the script lists out of address order, some of it far enough away
/// for thunks (functions that run from RAM), merges by address.
#[test]
fn exidx_rows_follow_addresses_a_script_sets_out_of_order() {
    let dir = &scratch_dir();
    let four = (".save {r4, lr}".to_owned(), Some(0x80a8_b0b0));
    let five = (".save {r4, r5, lr}".to_owned(), Some(0x80a9_b0b0));
    let cant = (".cantunwind".to_owned(), Some(CANTUNWIND));
    for (index, kinds) in [
        [&cant, &cant, &cant, &cant],
        [&cant, &four, &cant, &four],
        [&four, &cant, &four, &cant],
        [&four, &four, &five, &five],
        [&five, &cant, &cant, &five],
    ]
    .into_iter()
    .enumerate()
    {
        let names = ["low", "high", "middle", "ram"];
        for call in ["", " bl ram\n bl low\n bl high\n"] {
            let mut source = format!(
                ".syntax unified\n.globl __aeabi_unwind_cpp_pr0\n__aeabi_unwind_cpp_pr0 = 0\n.text\n.thumb\n.globl _start\n.type _start, %function\n.thumb_func\n_start:\n{call} bx lr\n"
            );
            for (name, kind) in names.iter().zip(kinds) {
                source += &function(name, &format!(".{name}"), &kind.0);
            }
            let object = assemble(dir, "thumbv7m-none-eabi", &format!("a{index}{}", call.len()), &source);
            for (order, script) in [
                (
                    "listed",
                    ".low 0x1000 : { *(.low) } .middle 0x2000 : { *(.middle) } .high 0x3000 : { *(.high) } .ram 0x20000000 : { *(.ram) }",
                ),
                (
                    "mixed",
                    ".high 0x3000 : { *(.high) } .low 0x1000 : { *(.low) } .ram 0x20000000 : { *(.ram) } .middle 0x2000 : { *(.middle) }",
                ),
            ] {
                std::fs::write(
                    dir.join("a.ld"),
                    format!("SECTIONS {{ .text 0x8000 : {{ *(.text) }} {script} .ARM.exidx 0x9000 : {{ *(.ARM.exidx*) }} }}\n"),
                )
                .unwrap();
                linked(
                    dir,
                    "ld",
                    &["-m", "armelf", "--no-check-sections", "-T", "a.ld", object.to_str().unwrap(), "-o", "a"],
                );
                let functions: Vec<_> = names.iter().zip(kinds).map(|(name, kind)| (*name, kind.1)).collect();
                let rows = check_unwind_table(&dir.join("a"), &functions);
                assert!(rows <= 7, "{index} {order} {call:?}: {rows} rows");
            }
        }
    }
}

/// Code that runs from RAM, listed before the code in flash, makes the unwind
/// table's rows out of order, and layout runs again for them. What a script
/// adds at the end of a section must not grow with that.
#[test]
fn padding_counts_once_when_the_unwind_table_is_laid_out_again() {
    let dir = &scratch_dir();
    let source = format!(
        ".syntax unified\n.thumb\n{}{}.section .vectors,\"a\",%progbits\n.word 1\n",
        function("_start", ".text", ".cantunwind"),
        function("ram", ".ram", ".cantunwind"),
    );
    let object = assemble(dir, "thumbv7m-none-eabi", "a", &source);
    std::fs::write(
        dir.join("a.ld"),
        "SECTIONS { .vectors 0 : { *(.vectors) . = 0x400; }\n\
         .ram 0x20000000 : { *(.ram) . = ALIGN(256); }\n\
         .text 0x400 : { *(.text) . = ALIGN(256); } .ARM.exidx : { *(.ARM.exidx*) } }\n",
    )
    .unwrap();
    for flavor in ["ld.bfd", "ld.lld"] {
        linked(dir, flavor, &["-m", "armelf", "-T", "a.ld", object.to_str().unwrap(), "-o", "a"]);
        let image = Image::read(&dir.join("a"));
        let sizes = [".vectors", ".ram", ".text"].map(|name| image.expect(name).size);
        assert_eq!(sizes, [0x400, 0x100, 0x100], "{flavor}");
    }
}

/// Zephyr's extension loader maps each kind of section of a relocatable file
/// as one range, which GNU ld's order allows.
#[test]
fn a_relocatable_file_groups_sections_by_kind() {
    let dir = &scratch_dir();
    let source = ".data\n.word 1\n.bss\n.zero 4\n.section .rodata.a,\"a\",%progbits\n.word 1\n\
                  .section .late,\"ax\",%progbits\n.globl late\nlate: .word .rodata.a\n.text\n.word late\n";
    let object = assemble(dir, "thumbv7m-none-eabi", "a", source);
    linked(dir, "ld.bfd", &["-m", "armelf", "-r", object.to_str().unwrap(), "-o", "a"]);
    let image = Image::read(&dir.join("a"));
    let offsets = [".text", ".late", ".rodata.a", ".data", ".bss"].map(|name| image.expect(name).offset);
    assert_eq!(offsets, [0x34, 0x38, 0x3c, 0x40, 0x44]);
}

/// Bare-metal ARM toolchains use 4 KiB pages, with a script too. With Linux's
/// 64 KiB, the headers and 32 KiB of padding would load before the code.
#[test]
fn a_scripted_segment_starts_at_its_code() {
    let dir = &scratch_dir();
    let object = assemble(dir, "thumbv7m-none-eabi", "a", ".globl _start\n_start: .word 0\n");
    std::fs::write(dir.join("a.ld"), "SECTIONS { .text 0x8000 : { *(.text) } }\n").unwrap();
    linked(dir, "ld", &["-m", "armelf", "-T", "a.ld", object.to_str().unwrap(), "-o", "a"]);
    assert_eq!(load_segments(&dir.join("a")), [(0x8000, 0x8000, 4, 4)]);
}

/// cortex-m-rt's `link.x` returns to flash for `.gnu.sgstubs`, which is empty
/// without CMSE code: the gap a program keeps before its code stays out of
/// the segments, which is what flashers write.
#[test]
fn a_gap_in_flash_stays_out_of_the_segments() {
    let dir = &scratch_dir();
    let source = ".section .vectors,\"a\",%progbits\n.word 1\n.text\n.globl _start\n_start: .word 2\n\
                  .section .rodata,\"a\",%progbits\n.word 3\n.data\n.word 4\n";
    let object = assemble(dir, "thumbv7m-none-eabi", "a", source);
    std::fs::write(
        dir.join("a.ld"),
        "MEMORY { FLASH : ORIGIN = 0, LENGTH = 1024K\n RAM : ORIGIN = 0x20000000, LENGTH = 64K }\n\
         SECTIONS { .vectors : { *(.vectors) } > FLASH .text 0x8000 : { *(.text) } > FLASH\n\
         .rodata : { *(.rodata) } > FLASH .data : { *(.data) } > RAM AT>FLASH\n\
         .gnu.sgstubs : ALIGN(32) { __veneer_base = .; *(.gnu.sgstubs*) } > FLASH }\n",
    )
    .unwrap();
    for flavor in ["ld", "ld.lld"] {
        linked(dir, flavor, &["-m", "armelf", "-T", "a.ld", object.to_str().unwrap(), "-o", "a"]);
        let loads = load_segments(&dir.join("a"));
        assert!(loads.iter().all(|&(_, _, filesz, _)| filesz <= 8), "{flavor}: {loads:x?}");
        assert_eq!(read_at_va(&dir.join("a"), 0x8000, 4), [2, 0, 0, 0], "{flavor}");
    }
}

/// `arm-none-eabi-gcc` passes no `-m`, and in a `-B` directory `ld.bfd` does
/// not name the target. Its unwinder reads TARGET2 (a caught type's address)
/// as PC-relative, not through the GOT as on Linux.
#[test]
fn the_driver_tells_bare_metal_from_linux() {
    let dir = &scratch_dir();
    let source = ".globl _start\n_start: .word sym(target2)\n.data\n.globl sym\nsym: .word 1\n";
    let object = assemble(dir, "thumbv7m-none-eabi", "a", source);
    for (driver, relative) in [("arm-none-eabi-g++", true), ("arm-linux-gnueabihf-gcc", false)] {
        uncached_in(bald_test_support_base::bald_as(dir, "ld.bfd"), dir)
            .env("COLLECT_GCC", format!("/usr/bin/{driver}"))
            .args([object.to_str().unwrap(), "-o", "a"])
            .checked_output();
        let image = Image::read(&dir.join("a"));
        let start = image.symbol("_start");
        let word = image.words(".text")[0];
        assert_eq!(word == (image.symbol("sym") - start) as u32, relative, "{driver}: {word:#x}");
    }
}

/// Startup code clears `.bss` by words from `__bss_start__`, which GNU ld's
/// bare-metal script aligns: a Cortex-M0 faults on an unaligned store.
#[test]
fn bss_starts_on_a_word() {
    let dir = &scratch_dir();
    let source = ".globl _start\n_start: .word __bss_start__, __bss_end__\n.data\n.byte 1, 2, 3\n.bss\n.space 9\n";
    let object = assemble(dir, "thumbv6m-none-eabi", "a", source);
    let addresses = ["-Ttext=0", "-Tdata=0x20000000"];
    linked(dir, "ld", &[&["-m", "armelf"], &addresses[..], &[object.to_str().unwrap(), "-o", "a"]].concat());
    assert_eq!(Image::read(&dir.join("a")).words(".text"), [0x2000_0004, 0x2000_0010]);
}

/// Zephyr links with `--orphan-handling=error` to find sections its scripts
/// forget; the merged attributes are one.
#[test]
fn attributes_are_orphans_where_the_script_forgets_them() {
    let dir = &scratch_dir();
    let arm = ".cpu cortex-m3\n.globl _start\n_start: .word 0\n";
    let riscv = ".attribute arch, \"rv64i\"\n.globl _start\n_start: ret\n";
    for (target, source, emulation, name) in [
        ("thumbv7m-none-eabi", arm, "armelf", ".ARM.attributes"),
        ("riscv64", riscv, "elf64lriscv", ".riscv.attributes"),
    ] {
        let object = assemble(dir, target, "a", source);
        for named in [false, true] {
            let last = if named { format!("{name} 0 : {{ *({name}) }}") } else { String::new() };
            let script = format!(
                "SECTIONS {{ .text : {{ *(.text .got* .igot* .iplt .rel*) }} .data : {{ *(.data .bss) }} {last}\n\
                 .symtab 0 : {{ *(.symtab) }} .strtab 0 : {{ *(.strtab) }} .shstrtab 0 : {{ *(.shstrtab) }} }}\n"
            );
            std::fs::write(dir.join("a.ld"), script).unwrap();
            let args = ["-m", emulation, "--orphan-handling=error", "-T", "a.ld", object.to_str().unwrap(), "-o", "a"];
            let out = link(dir, "ld", &args);
            let said = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.success(), named, "{name}: {said}");
            assert_eq!(said.contains(name), !named, "{said}");
        }
    }
}

/// GNU ld takes an RV64 library in an RV32 link and refuses only a member it
/// needs: U-Boot names the compiler's libgcc for programs that use none of it.
#[test]
fn a_library_of_the_other_width_serves_a_link_that_needs_nothing_of_it() {
    skip_unless!(tools_available(&["llvm-ar"]));
    let dir = &scratch_dir();
    let member = assemble(dir, "riscv64", "member", ".globl unused\nunused: ret\n");
    uncached_in("llvm-ar", dir).args(["rc", "libx.a"]).arg(&member).checked_output();
    let object = assemble(dir, "riscv32", "a", ".globl _start\n_start: ret\n");
    let args = ["-m", "elf32lriscv", object.to_str().unwrap(), "-L.", "-lx", "-o", "a"];
    linked(dir, "ld", &args);
    let needed = link(dir, "ld", &[&args[..], &["-u", "unused"]].concat());
    assert!(!needed.status.success());
    assert!(String::from_utf8_lossy(&needed.stderr).contains("ELFCLASS64"), "{needed:?}");
}
