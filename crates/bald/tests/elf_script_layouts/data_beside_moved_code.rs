//! Code that grows by veneers or shrinks by relaxation, beside data that a
//! script places or bounds itself.
#![cfg(target_os = "linux")]
use super::target_harness::{Personality, TARGETS, Target, check_output, each_target};

const ARM: Target = Target {
    cc: "arm-linux-gnueabihf-gcc",
    gnu_ld: "/opt/bald-test/binutils-2.44-arm-linux-gnueabihf/bin/arm-linux-gnueabihf-ld",
    runner: &["qemu-arm-static", "-L", "/usr/arm-linux-gnueabihf"],
};
const LOONGARCH: Target = Target {
    cc: "loongarch64-linux-gnu-gcc",
    gnu_ld: "/opt/bald-test/binutils-2.44-loongarch64-linux-gnu/bin/loongarch64-linux-gnu-ld",
    runner: &["qemu-loongarch64-static", "-L", "/usr/loongarch64-linux-gnu"],
};

/// Firmware runs its constructors from a table that a script bounds with
/// symbols inside `.text`, and calls code in RAM that branches do not reach.
/// The veneers went to the furthest input boundary in reach, the end of the
/// table, inside its bounds: the startup loop called veneer bytes as
/// function pointers. GNU ld and LLD put veneers right after code.
#[test]
fn veneers_stay_out_of_tables_that_a_script_bounds() {
    const SOURCE: &str = r#"
        typedef void (*Fn)(void);
        extern Fn table_start[], table_end[];
        static volatile int ran;
        __attribute__((section(".ramfunc"), noinline)) void in_ram(void) { ran += 1; }
        __attribute__((section(".text.first"))) void first(void) { in_ram(); ran += 10; }
        __attribute__((section(".text.second"))) void second(void) { in_ram(); ran += 10; }
        __attribute__((section(".table.1"), used)) static const Fn one = first;
        __attribute__((section(".table.2"), used)) static const Fn two = second;
        static void leave(int code) {
        #ifdef __arm__
            register int nr __asm__("r7") = 1; register int r0 __asm__("r0") = code;
            __asm__ volatile("svc 0" : : "r"(nr), "r"(r0));
        #else
            register long nr __asm__("x8") = 93; register long x0 __asm__("x0") = code;
            __asm__ volatile("svc 0" : : "r"(nr), "r"(x0));
        #endif
        }
        __attribute__((section(".text.start"))) void _start(void) {
            for (Fn *f = table_start; f < table_end; f++) (*f)();
            in_ram();
            leave(ran == 23 && table_end - table_start == 2 ? 0 : 1);
            __builtin_unreachable();
        }"#;
    const TABLE: &str = ". = ALIGN(8); table_start = .; KEEP(*(.table .table.*)) table_end = .;";
    for body in [
        format!("*(.text .text.*) *(.rodata*) {TABLE}"),
        format!("*(.text.start) {TABLE} *(.text .text.*)"),
        format!("{TABLE} *(.text .text.*) *(.rodata*)"),
    ] {
        let script = format!(
            "ENTRY(_start) SECTIONS {{ .text 0x400000 : {{ {body} }} .data 0x500000 : {{ *(.data*) *(.bss*) }}
             .ramfunc 0x20000000 : {{ *(.ramfunc) }} /DISCARD/ : {{ *(.comment .note* .eh_frame* .ARM.*) }} }}"
        );
        let files = [("a.c", SOURCE), ("s.ld", script.as_str())];
        let args = ["-Os", "-static", "-nostdlib", "-ffreestanding", "-fno-pic", "-no-pie", "-T", "s.ld", "a.c"];
        for personality in [Personality::Gnu, Personality::Lld] {
            check_output(&TARGETS[1..2], personality, &files, &args, "");
            check_output(&[ARM], personality, &files, &args, "");
            check_output(&[ARM], personality, &files, &[&args[..], &["-mthumb"]].concat(), "");
        }
    }
}

/// Sections and MEMORY regions placed right after code that fits only once
/// relaxed: both references link them (GNU ld 2.44 misreports the LoongArch
/// region as overflowing by a negative number). The checks ran on the sizes
/// from before relaxation: "section .cfg LMA overlaps section .text LMA".
/// `.cfg` is executable because it shares a page with the code.
#[test]
fn sections_that_relaxation_parts_do_not_overlap() {
    const RISCV: &str = ".globl _start\n_start:\n.rept 100\ncall f\n.endr\nlla t0, cfg\nlw a0, 0(t0)\nli a7, 93\necall
        f: ret\n.section .cfg,\"ax\"\ncfg: .word 0\n";
    const LOONG: &str = ".globl _start\n_start:\n.rept 60\nla.pcrel $a0, _start\n.endr\nla.pcrel $t0, cfg
        ld.w $a0, $t0, 0\nli.w $a7, 93\nsyscall 0\n.section .cfg,\"ax\"\ncfg: .word 0\n";
    const DISCARD: &str = "/DISCARD/ : { *(.comment .note* .riscv.attributes) }";
    let addressed = |at| {
        format!("ENTRY(_start) SECTIONS {{ .text 0x20000 : {{ *(.text) }} .cfg {at:#x} : {{ *(.cfg) }} {DISCARD} }}")
    };
    let regions = |length| {
        format!(
            "ENTRY(_start) MEMORY {{ BOOT : ORIGIN = 0x20000, LENGTH = {length} CFG : ORIGIN = 0x20000 + {length}, LENGTH = 64 }}
             SECTIONS {{ .text : {{ *(.text) }} >BOOT .cfg : {{ *(.cfg) }} >CFG {DISCARD} }}"
        )
    };
    let riscv = &TARGETS[2..];
    let args = ["-static", "-nostdlib", "-no-pie", "-T", "s.ld", "a.s"];
    for personality in [Personality::Gnu, Personality::Lld] {
        for (targets, source, fits) in [(riscv, RISCV, 0x200), (&[LOONGARCH][..], LOONG, 0x140)] {
            for script in [addressed(0x20000 + fits), regions(fits)] {
                let files = [("a.s", source), ("s.ld", script.as_str())];
                if targets.len() == 1 && fits == 0x140 && personality == Personality::Gnu && script.contains("MEMORY") {
                    each_target(targets, personality, &files, &args, |target, _, bald| {
                        assert_eq!(super::target_harness::run(target, &bald.unwrap()).trim(), "rc=Some(0)");
                    });
                    continue;
                }
                check_output(targets, personality, &files, &args, "");
            }
            // Relaxed code that still does not fit is an error, whether or
            // not the link relaxes anything.
            for script in [addressed(0x20040), regions(0x40)] {
                for source in [source, ".globl _start\n_start: .space 0x400\n.section .cfg,\"ax\"\n.word 1\n"] {
                    let files = [("a.s", source), ("s.ld", script.as_str())];
                    each_target(targets, personality, &files, &args, |target, reference, bald| {
                        assert!(reference.is_none_or(|r| r.is_err()), "{}: {script}", target.cc);
                        let error = bald.expect_err(&script);
                        assert!(error.contains("overlap") || error.contains("overflowed"), "{error}");
                    });
                }
            }
        }
    }
}
