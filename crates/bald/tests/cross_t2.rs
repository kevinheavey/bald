#![cfg(target_os = "linux")]

use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{readelf_stdout, sym_addr, sym_addr_opt};
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, uncached};

/// The final, empty function in .text.first shares its address with live
/// after the script reverses the two inputs. Its CANTUNWIND has no range.
#[test]
fn reordered_arm_exidx_keeps_the_live_program() {
    let Some(t) = TestDir::requiring(&["llvm-mc", "llvm-nm", "readelf"], "need LLVM tools and GNU readelf") else {
        return;
    };
    let obj = llvm_mc_file(
        t.dir.path(),
        "armv7-linux-gnueabihf",
        &[],
        "rows",
        r#"
        .syntax unified
        .arm
        .macro fn name, reg
        .section .text.\name,"ax",%progbits
        .global \name
        .type \name,%function
\name:
        .fnstart
        .save {r4-\reg,lr}
        push {r4-\reg,lr}
        pop {r4-\reg,pc}
        .fnend
        .endm
        fn live,r5
        fn dead,r6
        fn first,r7
        .global __aeabi_unwind_cpp_pr0
        .set __aeabi_unwind_cpp_pr0,first
        .fnstart
        .cantunwind
        .fnend
"#,
    );
    let script = t.write(
        "order.ld",
        "SECTIONS {
        .text 0x10000 : { *(.text.first) *(.text.live) *(.text.dead) }
        .ARM.exidx : { *(.ARM.exidx*) }
    }",
    );
    let image = t.path("image");
    for flavor in ["ld.bfd", "ld.lld"] {
        uncached(bald_executable())
            .args(["--flavor", flavor, "--gc-sections", "-e", "first", "-u", "live", "-T"])
            .arg(&script)
            .arg(&obj)
            .arg("-o")
            .arg(&image)
            .checked_output();
        assert_eq!(sym_addr_opt(&image, "dead"), None);
        let first = sym_addr(&image, "first");
        let live = sym_addr(&image, "live");
        assert_eq!(live, first + 8);
        let table = readelf_stdout(&["-u"], &image);
        // readelf resolves PREL31. Each program lasts until the next row.
        let rows: Vec<_> = table
            .lines()
            .filter_map(|line| {
                let (address, program) = line.strip_prefix("0x")?.split_once(": ")?;
                let start = u64::from_str_radix(address.split_whitespace().next()?, 16).unwrap();
                Some((start, program.split_whitespace().next()?))
            })
            .collect();
        assert!(rows.is_sorted_by_key(|row| row.0), "{table}");
        for (pc, expected) in [(first, "0x80abb0b0"), (live, "0x80a9b0b0"), (live + 8, "0x1")] {
            let row = rows.iter().rev().find(|row| row.0 <= pc);
            assert_eq!(row.copied(), Some((pc, expected)), "{flavor}: {table}");
        }
    }
}
