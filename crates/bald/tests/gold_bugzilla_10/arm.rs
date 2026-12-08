//! AArch64 and ARM: non-PIC shared libraries, TLS descriptors, BLX/BL
//! selection, long-branch stubs, `.ARM.exidx` coverage and GOTPAGE_LO15.

use super::*;

const A64_AS: &str = "aarch64-linux-gnu-as";
const A64_OBJDUMP: &str = "aarch64-linux-gnu-objdump";
const A64_GCC: &str = "aarch64-linux-gnu-gcc";
const A64_QEMU: &str = "qemu-aarch64-static";
const A64_SYSROOT: &str = "/usr/aarch64-linux-gnu";
const ARM_AS: &str = "arm-linux-gnueabihf-as";

/// Gold PR 19328: on AArch64 gold built a shared library from a non-PIC
/// object whose ADRP/ADD pair addresses the preemptible global `d`,
/// silently binding it locally. Like GNU ld (and gold on x86-64), it must
/// refuse and ask for -fPIC.
#[test]
fn pr_19328_aarch64_shared_from_non_pic_object_rejected() {
    let Some(f) = Fixture::new(&[A64_AS]) else { return };
    f.gas(
        A64_AS,
        "d",
        "\t.text\n\t.globl f\n\t.type f, %function\nf:\n\tadrp x0, d\n\tldr w0, [x0, :lo12:d]\n\tret\n\
         \t.data\n\t.globl d\n\t.type d, %object\nd:\n\t.word 5\n",
        &[],
    );
    let text = rejected(&f.gold(&["-shared", "d.o", "-o", "d.so"]), "non-PIC ADRP against a preemptible symbol");
    assert!(text.contains("R_AARCH64_ADR_PREL_PG_HI21") || text.contains("fPIC"), "{text}");
}

/// Gold PR 19353: an executable using a TLS variable from a shared library
/// through TLS descriptors (relaxed GD -> IE) but with no TLS section of its
/// own hit an internal error in `relocate_tls` (gold insisted on a TLS
/// segment). It must link and run.
#[test]
fn pr_19353_aarch64_tlsdesc_to_ie_without_tls_segment() {
    let Some(f) = Fixture::new(&[A64_GCC, A64_QEMU]) else { return };
    f.write("a1.c", "__thread void *tv;\nvoid *get(void) { return tv; }\n");
    f.driver_link_ok(A64_GCC, &["-O2", "-fPIC", "-shared", "-Wl,-soname,liba1.so", "-o", "liba1.so", "a1.c"]);
    f.cc(
        A64_GCC,
        "b1.c",
        "extern __thread void *tv;\nvoid *get(void);\n\
         int main(int argc, char **argv) { tv = argv; return get() == argv ? 0 : 1; }\n",
        &["-O2", "-fPIC"],
    );
    assert!(f.readelf(&["-r"], "b1.o").contains("R_AARCH64_TLSDESC_ADR_PAGE21"));
    f.driver_link_ok(A64_GCC, &["-o", "b1", "b1.o", "-L.", "-la1"]);
    assert!(!f.readelf(&["-l"], "b1").contains(" TLS "), "the executable should have no TLS segment");
    let run = f.qemu(A64_QEMU, A64_SYSROOT, "b1");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
}

/// Gold PR 19410: in ARM code gold turned `bl` into `blx` for Thumb targets
/// but left a `blx` to an ARM function as `blx`, switching to Thumb state
/// at an ARM address. A `blx fn` to ARM code must become `bl fn`.
#[test]
fn pr_19410_arm_blx_to_arm_target_becomes_bl() {
    let Some(f) = Fixture::new(&[ARM_AS]) else { return };
    f.gas(ARM_AS, "called", "\t.arm\n\t.globl fn\n\t.type fn, %function\nfn:\n\tbx lr\n", &[]);
    f.gas(ARM_AS, "caller", "\t.arm\n\t.globl _start\n_start:\n\tblx fn\n", &[]);
    f.gold_ok(&["-o", "out", "caller.o", "called.o"]);
    let start = f.symbol("out", "_start").unwrap();
    let fn_addr = f.symbol("out", "fn").unwrap();
    let (text_addr, _, _) = f.section("out", ".text").unwrap();
    let text = f.section_bytes("out", ".text");
    let at = (start - text_addr) as usize;
    let insn = u32::from_le_bytes(text[at..at + 4].try_into().unwrap());
    assert_eq!(insn >> 24, 0xeb, "expected an unconditional BL, got {insn:#010x}");
    let offset = (((insn & 0x00ff_ffff) << 8) as i32 >> 6) as i64;
    assert_eq!((start as i64 + 8 + offset) as u64, fn_addr, "bl must target fn");
}

/// Gold PR 19472: long-branch stubs in AArch64 shared libraries used an
/// absolute literal (`ldr x16, =target; br x16`) with no dynamic
/// relocation, so the branch went to the unrelocated address. Stubs in a
/// shared library must be PC-relative (ADRP/ADD).
#[test]
fn pr_19472_aarch64_shared_long_branch_stub_is_pc_relative() {
    let Some(f) = Fixture::new(&[A64_AS, A64_OBJDUMP]) else { return };
    f.gas(
        A64_AS,
        "far",
        "\t.text\n\t.globl caller\n\t.type caller, %function\ncaller:\n\tb farfn\n\
         \t.section .far,\"ax\",%progbits\n\t.globl farfn\n\t.hidden farfn\n\t.type farfn, %function\nfarfn:\n\tret\n",
        &[],
    );
    f.write(
        "far.t",
        "PHDRS { text PT_LOAD FILEHDR PHDRS; far PT_LOAD; dyn PT_DYNAMIC; }\nSECTIONS {\n  . = SIZEOF_HEADERS;\n\
         \x20 .text : { *(.text) } :text\n  .dynamic : { *(.dynamic) } :text :dyn\n  . = 0x10000000;\n\
         \x20 .far : { *(.far) } :far\n}\n",
    );
    f.gold_ok(&["-shared", "-T", "far.t", "far.o", "-o", "far.so"]);
    let disasm = f.stdout(A64_OBJDUMP, &["-d", "far.so"]);
    assert!(disasm.contains("adrp\tx16"), "expected a PC-relative stub:\n{disasm}");
    let relocs = f.readelf(&["-r"], "far.so");
    let absolute = disasm.contains("ldr\tx16") && !relocs.contains("R_AARCH64_RELATIVE");
    assert!(!absolute, "absolute stub without a dynamic relocation:\n{disasm}\n{relocs}");
}

/// Gold PR 19524 (GNU ld PR 17323 for gold): `-r` did not add an
/// EXIDX_CANTUNWIND entry for code without unwind information (`test`)
/// between two functions that have it, so after the relocatable link the
/// previous function's entry covered `test`. GNU ld's unwind-rel test
/// expects a `[cantunwind]` entry at `test`.
#[test]
#[ignore = "Bald has this bug (gold PR 19524): ld.lld 18 -r also concatenates .ARM.exidx without adding EXIDX_CANTUNWIND entries (gold PR 19524)"]
fn pr_19524_arm_relocatable_adds_cantunwind() {
    let Some(f) = Fixture::new(&[ARM_AS, "readelf"]) else { return };
    let unwound = |name: &str| {
        format!(
            "\t.syntax unified\n\t.text\n\t.global {name}\n\t.type {name}, %function\n{name}:\n\t.fnstart\n\t.save {{r4, lr}}\n\tbx lr\n\t.fnend\n"
        )
    };
    f.gas(ARM_AS, "unwind-rel1", &unwound("_start"), &["-march=armv7-a"]);
    f.gas(
        ARM_AS,
        "unwind-rel2",
        "\t.syntax unified\n\t.text\n\t.global test\n\t.type test, %function\ntest:\n\tbx lr\n",
        &["-march=armv7-a"],
    );
    f.gas(ARM_AS, "unwind-rel3", &unwound("end"), &["-march=armv7-a"]);
    f.gold_ok(&["-r", "unwind-rel1.o", "unwind-rel2.o", "unwind-rel3.o", "-o", "unwind-rel.o"]);
    let unwind = f.readelf(&["-u"], "unwind-rel.o");
    assert!(unwind.contains("0x4 <test>: 0x1 [cantunwind]"), "{unwind}");
}

/// Gold PR 19611: when two `.text` sections are merged and the second
/// starts with code that has no unwind entry, the first section's last
/// entry ended up covering it. GNU ld's unwind-mix test expects a
/// `[cantunwind]` entry at the start of the second section
/// (`__aeabi_unwind_cpp_pr1`).
#[test]
#[ignore = "Bald has this bug (gold PR 19611): ld.lld 18 also adds no EXIDX_CANTUNWIND for code before a section's first unwind entry (gold PR 19611)"]
fn pr_19611_arm_exidx_gap_at_merged_section_start() {
    let Some(f) = Fixture::new(&[ARM_AS, "readelf"]) else { return };
    let source = |personality: &str, func: &str, vsave: &str| {
        format!(
            "\t.syntax unified\n\t.text\n\t.global {personality}\n\t.type {personality}, %function\n{personality}:\n\tbx lr\n\n\
             \t.global {func}\n\t.type {func}, %function\n{func}:\n\t.fnstart\n\t.save {{r4, lr}}\n{vsave}\tbx lr\n\t.fnend\n"
        )
    };
    f.gas(
        ARM_AS,
        "mix1",
        &source("__aeabi_unwind_cpp_pr0", "_start", "\t.vsave {d0}\n\t.vsave {d4}\n"),
        &["-march=armv7-a"],
    );
    f.gas(ARM_AS, "mix2", &source("__aeabi_unwind_cpp_pr1", "end", ""), &["-march=armv7-a"]);
    f.gold_ok(&["mix1.o", "mix2.o", "-o", "mix"]);
    let unwind = f.readelf(&["-u"], "mix");
    let pr1 = f.symbol("mix", "__aeabi_unwind_cpp_pr1").unwrap();
    let entry = format!("{pr1:#x} <__aeabi_unwind_cpp_pr1>: 0x1 [cantunwind]");
    assert!(unwind.contains(&entry), "missing `{entry}`:\n{unwind}");
}

/// Gold PR 19987: R_AARCH64_LD64_GOTPAGE_LO15 (`ldr x2, [x1,
/// #:gotpage_lo15:var]` after `adrp x1, _GLOBAL_OFFSET_TABLE_`) had no
/// entry in gold's relocation table and crashed it. It must load the GOT
/// entry of `var`: the program exits with `var`'s value, 42.
#[test]
fn pr_19987_aarch64_ld64_gotpage_lo15() {
    let Some(f) = Fixture::new(&[A64_AS, A64_QEMU]) else { return };
    f.gas(
        A64_AS,
        "gp",
        "\t.text\n\t.globl _start\n\t.type _start, %function\n_start:\n\tadrp x1, _GLOBAL_OFFSET_TABLE_\n\
         \tldr x2, [x1, #:gotpage_lo15:var]\n\tldr w0, [x2]\n\tmov x8, #93\n\tsvc #0\n\
         \t.data\n\t.globl var\nvar:\n\t.word 42\n",
        &[],
    );
    assert!(f.readelf(&["-r"], "gp.o").contains("R_AARCH64_LD64_GOTPAGE_LO15"));
    f.gold_ok(&["-static", "gp.o", "-o", "gp"]);
    let run = f.qemu(A64_QEMU, A64_SYSROOT, "gp");
    assert_eq!(run.status.code(), Some(42), "{}", stderr(&run));
}
