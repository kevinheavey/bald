#![cfg(target_os = "linux")]
use crate::support::assemble;
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, scratch_dir, uncached};
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::skip_unless;
use std::path::PathBuf;
use std::process::Command;

const BTI_NOTE: &str = ".section .note.gnu.property,\"a\"\n.p2align 3\n.word 4, 16, 5\n.asciz \"GNU\"\n\
                        .word 0xc0000000, 4, 1, 0\n";

/// GNU ld 2.44 and LLD 23 link this BTI program (a call from
/// code 132 MiB past `.plt` to a shared library function, so it needs a
/// range-extension veneer to the PLT entry, with `-z force-bti`); the result
/// runs and exits 42 under `qemu-aarch64 -cpu max`.
#[test]
fn aarch64_bti_veneer_to_a_far_plt_entry_links_and_runs() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc unavailable");
    let d = &scratch_dir();
    let triple = "aarch64-linux-gnu";
    let note = assemble(d, triple, "note", BTI_NOTE);
    let lib = assemble(d, triple, "lib", ".text\n.globl ext\n.type ext,%function\next:\n bti c\n mov x0, #42\n ret\n");
    let main = assemble(
        d,
        triple,
        "main",
        ".text\n.globl _start\n.type _start,%function\n_start:\n bti c\n bl farfn\n mov x8, #93\n svc #0\n\
         .section .text.pad,\"ax\",@nobits\n.space 0x8400000\n\
         .section .text.far,\"ax\",@progbits\n.type farfn,%function\nfarfn:\n b ext\n",
    );
    for flavor in ["ld", "ld.lld"] {
        let so = d.join("libext.so");
        let out = uncached(bald_as(d, flavor))
            .args(["-shared", "-soname", "libext.so"])
            .arg(&lib)
            .input_output(&note, &so)
            .output()
            .unwrap();
        assert!(out.status.success(), "{flavor} -shared: {}", String::from_utf8_lossy(&out.stderr));
        let exe = d.join("a.out");
        let out = uncached(bald_as(d, flavor))
            .args(["-z", "force-bti", "-dynamic-linker", "/lib/ld-linux-aarch64.so.1"])
            .arg(&main)
            .arg(&note)
            .input_output(&so, &exe)
            .output()
            .unwrap();
        assert!(out.status.success(), "{flavor}: link failed: {}", String::from_utf8_lossy(&out.stderr));
        let sysroot = std::env::var_os("BALD_TEST_AARCH64_SYSROOT")
            .map(PathBuf::from)
            .unwrap_or_else(|| bald_test_support_base::cross::sysroot_path("/usr/aarch64-linux-gnu"));
        if available("qemu-aarch64-static") && sysroot.join("lib/ld-linux-aarch64.so.1").exists() {
            let run = Command::new("qemu-aarch64-static")
                .args(["-cpu", "max", "-L"])
                .arg(&sysroot)
                .arg("-E")
                .arg(format!("LD_LIBRARY_PATH={}", d.display()))
                .arg(&exe)
                .output()
                .unwrap();
            assert_eq!(run.status.code(), Some(42), "{flavor}: {}", String::from_utf8_lossy(&run.stderr));
        }
        std::fs::remove_file(&exe).unwrap();
    }
}

/// LLD 23 (and GNU ld 2.44) link this static program and it runs,
/// exiting 42 under qemu-aarch64.
#[test]
fn lld_static_far_call_with_init_array_end_links_and_runs() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc unavailable");
    let d = &scratch_dir();
    let obj = assemble(
        d,
        "aarch64-linux-gnu",
        "a",
        ".text\n.globl _start\n.type _start,%function\n_start:\n bl farfn\n\
         adrp x1, __init_array_end\n add x1, x1, :lo12:__init_array_end\n\
         adrp x2, __init_array_start\n add x2, x2, :lo12:__init_array_start\n\
         sub x1, x1, x2\n add x0, x0, x1\n mov x8, #93\n svc #0\n\
         .section .init_array,\"aw\",@init_array\n.p2align 3\n.quad 0\n\
         .section .text.pad,\"ax\",@nobits\n.space 0x8400000\n\
         .section .text.far,\"ax\",@progbits\n.type farfn,%function\nfarfn:\n mov x0, #34\n ret\n",
    );
    let exe = d.join("a.out");
    uncached(bald_as(d, "ld.lld")).args(["-static", "-e", "_start"]).input_output(&obj, &exe).checked_output();
    if available("qemu-aarch64-static") {
        let run = Command::new("qemu-aarch64-static").arg(&exe).output().unwrap();
        assert_eq!(run.status.code(), Some(42), "{}", String::from_utf8_lossy(&run.stderr));
    }
    std::fs::remove_file(&exe).unwrap();
}

/// A BTI veneer to a function without a landing pad goes through a pad,
/// `bti c; b target`. One 128 MiB into its input section is out of reach of
/// a pad before the section, so its pad follows the section, as GNU ld's
/// does, and the link succeeds with each pad branching to its target.
#[test]
fn aarch64_bti_pad_for_a_target_deep_in_its_section_follows_the_section() {
    skip_unless!(available("llvm-mc") && available("llvm-objdump"), "skipping: llvm-mc or llvm-objdump unavailable");
    let d = &scratch_dir();
    let main = assemble(
        d,
        "aarch64-linux-gnu",
        "main",
        &format!(
            "{BTI_NOTE}.text\n.globl _start\n.type _start,%function\n_start:\n bti c\n bl sfar\n b sfar2\n ret\n\
             .section .text.far,\"ax\",@progbits\n.space 0x8000000\n\
             .type sfar,%function\nsfar:\n ret\n.type sfar2,%function\nsfar2:\n nop\n ret\n"
        ),
    );
    // (The personalities share the pads; one 128 MiB link is enough.)
    for flavor in ["ld"] {
        let exe = d.join("a.out");
        let out = uncached(bald_as(d, flavor)).input_output(&main, &exe).output().unwrap();
        assert!(out.status.success(), "{flavor}: link failed: {}", String::from_utf8_lossy(&out.stderr));
        // Both pads must follow the far input section. Start at its last function
        // so objdump never expands the preceding 128 MiB of padding.
        let start = Image::read(&exe).symbol("sfar2");
        let listing = Command::new("llvm-objdump")
            .args(["-d", "--no-show-raw-insn"])
            .arg(format!("--start-address={start:#x}"))
            .arg(&exe)
            .checked_output();
        let listing = String::from_utf8_lossy(&listing.stdout);
        // A pad for each target: `bti c`, then a `b` to it.
        let lines: Vec<&str> = listing.lines().collect();
        for target in ["sfar", "sfar2"] {
            let padded = lines.windows(2).any(|pair| {
                pair[0].ends_with("\tbti\tc") && pair[1].contains("\tb\t") && pair[1].ends_with(&format!("<{target}>"))
            });
            assert!(padded, "{flavor}: no pad branches to {target}");
        }
        std::fs::remove_file(&exe).unwrap();
    }
}

/// GNU ld's far stub from Thumb code to a script-defined Thumb entry
/// (`rom_t = 0x3000001;`) keeps the value's Thumb bit: the veneer cleared
/// it and the Thumb ROM code ran as ARM (SIGILL). GNU ld 2.44's program
/// exits 16 under qemu-arm.
#[test]
fn gnu_far_veneer_to_a_script_thumb_address_enters_thumb() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc unavailable");
    let d = &scratch_dir();
    let triple = "armv7a-linux-gnueabihf";
    let main = assemble(
        d,
        triple,
        "main",
        ".syntax unified\n.text\n.thumb\n.globl _start\n.thumb_func\n_start:\n bl rom_t\n mov r4, r0\n\
         bl rom_t2\n add r0, r0, r4\n movs r7, #1\n svc #0\n",
    );
    let rom = assemble(
        d,
        triple,
        "rom",
        ".syntax unified\n.section .rom,\"ax\"\n.thumb\n.thumb_func\nromt: movs r0, #7\n bx lr\n\
         .thumb_func\nromt2: movs r0, #9\n bx lr\n",
    );
    let script = d.join("rom.ld");
    std::fs::write(
        &script,
        "SECTIONS { . = 0x10000; .text : { *(.text) } .rom 0x3000000 : { *(.rom) } }\n\
         rom_t = 0x3000001;\nPROVIDE(rom_t2 = 0x3000005);\n",
    )
    .unwrap();
    let exe = d.join("a.out");
    uncached(bald_as(d, "ld"))
        .args(["-m", "armelf_linux_eabi", "--entry=0x10001", "-T"])
        .arg(&script)
        .arg(&main)
        .input_output(&rom, &exe)
        .checked_output();
    if available("qemu-arm") {
        let run = Command::new("qemu-arm").arg(&exe).output().unwrap();
        assert_eq!(run.status.code(), Some(16), "{}", String::from_utf8_lossy(&run.stderr));
    }
}
