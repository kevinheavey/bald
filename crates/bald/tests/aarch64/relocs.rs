use bald_test_support_base::cross::Cross;
use bald_test_support_base::elf_tools::{available, clang_object};
use bald_test_support_cross_tools::aarch64_glibc;
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_elf::aarch64::{A, tools};
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

/// The instruction mnemonics of `func` in `exe`.
fn mnemonics(t: &Cross, exe: &str, func: &str) -> Vec<String> {
    let dis = t.view("objdump", &["-d", &format!("--disassemble={func}")], exe);
    dis.lines().filter_map(|line| Some(line.split('\t').nth(2)?.trim().to_string())).collect()
}

/// A GOT load whose target lies more than 4 GiB of pages from the code keeps
/// its slot, as in lld (GNU ld never relaxes it): relaxed to `adrp`/`add`,
/// the ADRP could not reach. `--no-relax` keeps every GOT load.
#[test]
fn got_load_out_of_adrp_reach_keeps_its_slot() {
    let Some(t) = aarch64_glibc() else {
        return;
    };
    t.write("big.c", "char big[5UL << 30];\n");
    t.write("var.c", "int var __attribute__((section(\".bss.zzz\")));\nint near = 5;\n");
    t.write(
        "main.c",
        r#"
#include <stdio.h>
extern int var, near;
extern char big[];
__attribute__((noinline)) int *get(void) { return &var; }
__attribute__((noinline)) int *get_near(void) { return &near; }
int main(void) {
    var = 42;
    big[0] = 1;
    printf("%d %d %d\n", *get(), *get_near(), get() == &var);
    return 0;
}
"#,
    );
    t.cc(&["-O2", "-fPIC", "-c", "big.c", "var.c", "main.c"]);
    let objects = ["big.o", "var.o", "main.o"];
    for (exe, extra) in [("pie", &["-pie"][..]), ("no-relax", &["-Wl,--no-relax"])] {
        t.cc(&[&objects[..], extra, &["-o", exe]].concat());
        t.gnu(&[&objects[..], extra, &["-o", &format!("{exe}-gnu")]].concat());
        t.expect(exe, "42 5 1\n");
        t.expect(&format!("{exe}-gnu"), "42 5 1\n");
        // The far target keeps its load; the near one relaxes unless
        // relaxation is off.
        assert_eq!(mnemonics(&t, exe, "get")[..2], ["adrp", "ldr"], "{exe}");
        let near = if exe == "no-relax" { "ldr" } else { "add" };
        assert_eq!(mnemonics(&t, exe, "get_near")[1], near, "{exe}");
    }
}

/// An undefined weak thread-local in a static image sits at TP offset 0,
/// through local-exec and through the TLSDESC and
/// traditional general-dynamic sequences relaxed to it, and through an
/// initial-exec GOT slot. A dynamic PIE's unresolved TLSDESC instead
/// resolves to null: GNU's AArch64 backend ignores the switch requesting
/// loader-less weak references.
#[test]
fn undefined_weak_thread_local_is_at_the_thread_pointer() {
    let Some(t) = aarch64_glibc() else {
        return;
    };

    t.write(
        "wt.c",
        r#"
#include <stdio.h>
extern __thread int wtls __attribute__((weak));
int main(void) {
    char *tp;
    __asm__("mrs %0, tpidr_el0" : "=r"(tp));
    printf("%d %d\n", &wtls != 0, (char *)&wtls == tp);
    return 0;
}
"#,
    );
    for (model, flags) in [
        ("desc", &["-fPIC"][..]),
        ("trad", &["-fPIC", "-mtls-dialect=trad"]),
        ("le", &["-ftls-model=local-exec"]),
        ("ie", &["-fPIC", "-ftls-model=initial-exec"]),
    ] {
        let obj = format!("wt-{model}.o");
        t.cc(&[flags, &["-O2", "-c", "wt.c", "-o", &obj]].concat());
        // GNU's AArch64 backend ignores nodynamic-undefined-weak. In a
        // dynamic PIE an unresolved descriptor therefore produces a null
        // address, while the other models retain their TP-relative result.
        for mode in ["-static", "-static-pie", "-pie"] {
            if model == "le" && mode != "-static" {
                continue;
            }
            let exe = format!("wt-{model}{mode}");
            let weak = if mode == "-pie" { &["-Wl,-z,nodynamic-undefined-weak"][..] } else { &[] };
            t.cc(&[&[mode][..], weak, &[&obj, "-o", &exe]].concat());
            let expected = if model == "desc" && mode == "-pie" { "0 0\n" } else { "1 1\n" };
            t.expect(&exe, expected);
        }
    }
    t.gnu(&["-pie", "-Wl,-z,nodynamic-undefined-weak", "wt-desc.o", "-o", "wt-desc-nodynamic-gnu"]);
    t.expect("wt-desc-nodynamic-gnu", "0 0\n");
    // Retain the default loader-bound policy too, against GNU ld: the
    // unresolved descriptor's address is null, not TP offset zero.
    t.cc(&["-pie", "wt-desc.o", "-o", "wt-desc-loader"]);
    t.gnu(&["-pie", "wt-desc.o", "-o", "wt-desc-loader-gnu"]);
    t.expect("wt-desc-loader", "0 0\n");
    t.expect("wt-desc-loader-gnu", "0 0\n");
    // Local-exec adds GNU ld's zero offset to the thread pointer, in both
    // halves.
    t.gnu(&["-static", "wt-le.o", "-o", "wt-le-gnu"]);
    let zero_adds = |exe: &str| {
        let dis = t.view("objdump", &["-d", "--disassemble=main"], exe);
        dis.lines()
            .filter_map(|line| line.split_once("\tadd\t"))
            .filter(|(_, operands)| {
                let fields: Vec<&str> = operands.split(", ").collect();
                fields.len() >= 3 && fields[0] == fields[1] && fields[2] == "#0x0"
            })
            .count()
    };
    assert_eq!(zero_adds("wt-le-static"), 2);
    assert_eq!(zero_adds("wt-le-gnu"), 2);
}

/// `-mcmodel=tiny` code: an initial-exec access loads its TP offset with a
/// literal `ldr` of the GOT slot (`TLSIE_LD_GOTTPREL_PREL19`), and `-fpic`
/// code loads addresses the same way (`GOT_LD_PREL19`). Both keep their
/// slots in every output, as in GNU ld.
#[test]
fn tiny_code_model_literal_got_loads_run() {
    let Some(t) = aarch64_glibc() else {
        return;
    };
    t.write(
        "tls.c",
        "#include <stdio.h>\nextern __thread int v;\n\
         int main(void) { printf(\"%d\\n\", v); return 0; }\n",
    );
    t.write("tls_def.c", "__thread int v = 42;\n");
    t.write(
        "got.c",
        "#include <stdio.h>\nextern int gv; extern int f(void); int lib_gv(void);\n\
         int (*fp)(void) = f;\n\
         int main(void) { printf(\"%d %d %d %d\\n\", gv, f(), fp(), lib_gv()); return 0; }\n",
    );
    t.write("got_def.c", "int gv = 7;\nint f(void) { return 3; }\n");
    t.write("got_lib.c", "extern int gv;\nint lib_gv(void) { return gv + 1; }\n");
    t.cc(&["-O2", "-mcmodel=tiny", "-c", "tls.c", "tls_def.c"]);
    t.cc(&["-O2", "-mcmodel=tiny", "-fPIC", "-c", "got.c", "got_def.c", "got_lib.c"]);
    let relocations = t.readelf(&["-r"], "tls.o") + &t.readelf(&["-r"], "got.o");
    assert!(relocations.contains("R_AARCH64_TLSIE_LD_GOTTPREL_PREL19"));
    assert!(relocations.contains("R_AARCH64_GOT_LD_PREL19"));
    for mode in ["-no-pie", "-pie", "-static", "-static-pie"] {
        let (tls, got) = (format!("tls{mode}"), format!("got{mode}"));
        t.cc(&[mode, "tls.o", "tls_def.o", "-o", &tls]);
        t.expect(&tls, "42\n");
        t.cc(&[mode, "got.o", "got_def.o", "got_lib.o", "-o", &got]);
        t.expect(&got, "7 3 3 8\n");
    }
    // From a shared library: the program's thread-local through a
    // TLS_TPREL64 slot, the library's data through GLOB_DAT ones.
    t.cc(&["-O2", "-mcmodel=tiny", "-fPIC", "-c", "tls_def.c", "-o", "tls_pic.o"]);
    t.cc(&["-shared", "tls_pic.o", "-o", "libtd.so"]);
    t.cc(&["-shared", "got_def.o", "got_lib.o", "-o", "libgd.so"]);
    t.cc(&["tls.o", "-L.", "-ltd", "-o", "tls-dyn"]);
    t.expect("tls-dyn", "42\n");
    t.cc(&["got.o", "-L.", "-lgd", "-o", "got-dyn"]);
    t.expect("got-dyn", "7 3 3 8\n");
    let dynamic = t.dynamic_relocations("libgd.so", "R_AARCH64_");
    assert!(dynamic.contains(&"R_AARCH64_GLOB_DAT gv".to_string()), "{dynamic:?}");
}

/// Local-dynamic TLS and the MOVW forms of initial-exec: the small and
/// tiny sequences and the variable's DTPREL offset in ADD and load forms,
/// and the GOT slot's offset from `_GLOBAL_OFFSET_TABLE_` by movz/movk.
const TLS_SEQUENCES: &str = r#"
	.text
	.globl	ld_small, ld_tiny, ie_large, tv
	.hidden	tv
	.type	ld_small, %function
ld_small:
	stp	x29, x30, [sp, #-16]!
	adrp	x0, :tlsldm:tv
	add	x0, x0, :tlsldm_lo12_nc:tv
	bl	__tls_get_addr
	add	x0, x0, :dtprel_hi12:tv
	add	x0, x0, :dtprel_lo12_nc:tv
	ldp	x29, x30, [sp], #16
	ret
	.type	ld_tiny, %function
ld_tiny:
	stp	x29, x30, [sp, #-16]!
	adr	x0, :tlsldm:tv
	bl	__tls_get_addr
	ldr	x1, [x0, :dtprel_lo12:tv]
	add	x0, x0, :dtprel_lo12:tv
	ldp	x29, x30, [sp], #16
	ret
	.type	ie_large, %function
ie_large:
	adrp	x2, _GLOBAL_OFFSET_TABLE_
	add	x2, x2, :lo12:_GLOBAL_OFFSET_TABLE_
	movz	x0, #:gottprel_g1:itv
	movk	x0, #:gottprel_g0_nc:itv
	ldr	x0, [x2, x0]
	mrs	x1, tpidr_el0
	add	x0, x0, x1
	ret
	.section .tbss,"awT",%nobits
	.p2align 3
	.zero	24
tv:	.zero	8
"#;

const TLS_MAIN: &str = r#"
#include <stdio.h>
extern __thread long itv;
long *ld_small(void), *ld_tiny(void), *ie_large(void), *c_tv(void);
int main(void) {
    *ld_small() = 5;
    printf("%d %d %ld %d\n", ld_small() == c_tv(), ld_tiny() == c_tv(), *ld_tiny(),
           ie_large() == &itv);
    return 0;
}
"#;

#[test]
fn local_dynamic_and_large_initial_exec_run() {
    let Some(t) = aarch64_glibc() else {
        return;
    };
    t.write("tls.s", TLS_SEQUENCES);
    t.write("main.c", TLS_MAIN);
    t.write(
        "helper.c",
        "extern __thread long tv __attribute__((visibility(\"hidden\")));\n\
         long *c_tv(void) { return &tv; }\n__thread long itv = 3;\n",
    );
    t.cc(&["-O2", "-fPIC", "-c", "tls.s", "main.c", "helper.c"]);
    let want = "1 1 5 1\n";
    let objects = ["main.o", "tls.o", "helper.o"];
    for mode in ["-no-pie", "-pie", "-static", "-static-pie"] {
        let exe = format!("tls{mode}");
        t.cc(&[&[mode][..], &objects, &["-o", &exe]].concat());
        t.expect(&exe, want);
    }
    // A library keeps the sequences: the module's pair (DTPMOD64 against
    // no symbol) and an imported TP offset.
    t.cc(&["-shared", "tls.o", "helper.o", "-o", "libtls.so"]);
    t.cc(&["main.o", "-L.", "-ltls", "-o", "tls-dyn"]);
    t.expect("tls-dyn", want);
    let dynamic = t.dynamic_relocations("libtls.so", "R_AARCH64_TLS");
    assert!(dynamic.contains(&"R_AARCH64_TLS_DTPMOD64 ".to_string()), "{dynamic:?}");
    assert!(dynamic.contains(&"R_AARCH64_TLS_TPREL64 itv".to_string()), "{dynamic:?}");
    // An executable rewrites both local-dynamic sequences as GNU ld does:
    // `mrs x0, tpidr_el0`, `add x0, x0, #0x10` and no call.
    t.gnu(&["-static", "main.o", "tls.o", "helper.o", "-o", "tls-gnu"]);
    for exe in ["tls-static", "tls-gnu"] {
        for func in ["ld_small", "ld_tiny"] {
            let dis = t.view("objdump", &["-d", &format!("--disassemble={func}")], exe);
            assert!(dis.contains("d53bd040") && dis.contains("91004000"), "{exe}: {dis}");
            assert!(!dis.contains("\tbl\t"), "{exe}: {dis}");
        }
    }
}

/// Signed MOVW forms: of S + A (`MOVW_SABS_G*`, MOVN for a negative value)
/// and of S + A - P (`MOVW_PREL_G*`, forward and back).
const MOVW_SEQUENCES: &str = r#"
	.text
	.globl	prel_fwd, prel_back, sabs_neg, sabs_small, sabs_gv
	.type	prel_fwd, %function
prel_fwd:
1:	movz	x0, #:prel_g1:gv
	movk	x0, #:prel_g0_nc:gv+4
	adr	x1, 1b
	add	x0, x0, x1
	ret
before:
	nop
	.type	prel_back, %function
prel_back:
1:	movz	x0, #:prel_g1:before
	movk	x0, #:prel_g0_nc:before+4
	adr	x1, 1b
	add	x0, x0, x1
	adr	x2, before
	sub	x0, x0, x2
	ret
	.type	sabs_neg, %function
sabs_neg:
	movz	x0, #:abs_g1_s:neg
	movk	x0, #:abs_g0_nc:neg
	ret
	.type	sabs_small, %function
sabs_small:
	movz	x0, #:abs_g0_s:small
	ret
	.type	sabs_gv, %function
sabs_gv:
	movz	x0, #:abs_g2_s:gv
	movk	x0, #:abs_g1_nc:gv
	movk	x0, #:abs_g0_nc:gv
	ret
"#;

#[test]
fn signed_and_pc_relative_movw_forms_run() {
    let Some(t) = aarch64_glibc() else {
        return;
    };
    t.write("movw.s", MOVW_SEQUENCES);
    t.write("abs.s", "\t.globl neg, small\n\t.set neg, -0x12345\n\t.set small, -5\n");
    t.write(
        "main.c",
        r#"
#include <stdio.h>
long gv = 1;
long *prel_fwd(void);
long prel_back(void), sabs_neg(void), sabs_small(void), sabs_gv(void);
int main(void) {
    printf("%d %ld %ld %ld %d\n", prel_fwd() == &gv, prel_back(), sabs_neg(), sabs_small(),
           sabs_gv() == (long)&gv);
    return 0;
}
"#,
    );
    t.cc(&["-O2", "-c", "movw.s", "abs.s", "main.c"]);
    for mode in ["-no-pie", "-static"] {
        let exe = format!("movw{mode}");
        t.cc(&[mode, "main.o", "movw.o", "abs.o", "-o", &exe]);
        t.expect(&exe, "1 0 -74565 -5 1\n");
    }
    // An absolute address built in registers cannot move with a PIE, as GNU
    // ld also refuses; like GNU ld, its unchecked groups refuse even an
    // absolute symbol there (Y29-3).
    let err = t.fails(&["-pie", "main.o", "movw.o", "abs.o", "-o", "movw-pie"]);
    assert!(err.contains("R_AARCH64_MOVW_UABS_G0_NC against `neg`"), "{err}");
}

/// A local-dynamic DTPREL offset (`:dtprel_hi12:c`) is one in this module's
/// TLS block, which a thread-local another module defines does not have:
/// GNU ld refuses the link ("TLS relocation ... against undefined symbol"),
/// in an executable and a library alike, where bald linked it. The same
/// object links once the variable is the module's own.
#[test]
fn local_dynamic_offset_of_another_modules_thread_local_is_refused() {
    let Some(t) = aarch64_glibc() else {
        return;
    };
    t.write("def.c", "__thread int c = 100;\n");
    t.write(
        "ld.s",
        "\t.text\n\t.globl get\nget:\n\tstp x29, x30, [sp, -16]!\n\
         \tadrp x0, :tlsldm:c\n\tadd x0, x0, :tlsldm_lo12_nc:c\n\tbl __tls_get_addr\n\
         \tadd x0, x0, :dtprel_hi12:c\n\tadd x0, x0, :dtprel_lo12_nc:c\n\
         \tldp x29, x30, [sp], 16\n\tret\n",
    );
    t.cc(&["-O2", "-fPIC", "-c", "def.c", "-o", "def.o"]);
    t.cc(&["-c", "ld.s", "-o", "ld.o"]);
    t.bald_ok(&["-shared", "def.o", "-o", "libdef.so"]);
    for args in [&["-e", "get", "ld.o", "libdef.so", "-o", "exe"][..], &["-shared", "ld.o", "-o", "libld.so"]] {
        let refused = t.bald(args);
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(
            !refused.status.success()
                && stderr.contains("unresolvable R_AARCH64_TLSLD_ADD_DTPREL_HI12 relocation against symbol `c`"),
            "{args:?}: {stderr}"
        );
    }
    t.bald_ok(&["-shared", "ld.o", "def.o", "-o", "libboth.so"]);
}

/// Tiny-model code loads GOT slots and data from within ±1 MiB. The room an
/// incremental link leaves after the unwind records, between the code and
/// the GOT, moved both out of reach: the link failed.
#[test]
fn incremental_room_keeps_tiny_model_references_in_reach() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let qemu = ["qemu-aarch64-static", "qemu-aarch64"].into_iter().find(|qemu| available(qemu));
    let t = A::new();
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_test_support_base::bald_bfd_executable(), &lld).unwrap();
    for linker in [bald_test_support_base::bald_bfd_executable(), lld] {
        let exe = t.path("tiny");
        let cache = t.path("cache");
        for value in [5, 6] {
            let object = clang_object(
                &t.path("tiny.s"),
                &format!(
                    ".globl _start, value, tls\n.section .rodata,\"a\"\nword: .quad 20\n.data\nvalue: .quad {value}\n\
                     .section .tdata,\"awT\"\ntls: .quad 1\n.text\n_start: ldr x1, :got:value\n ldr x0, [x1]\n\
                     ldr x1, word\n adr x2, word\n ldr x2, [x2]\n ldr x3, :gottprel:tls\n\
                     add x0, x0, x1\n add x0, x0, x2\n cbnz x3, 1f\n mov x0, #1\n1: mov x8, #93\n svc #0\n\
                     .rept 14000\n.cfi_startproc\n nop\n.cfi_endproc\n.endr\n"
                ),
                &["-target", "aarch64-linux-gnu"],
            );
            uncached(&linker)
                .env("BALD_CACHE", &cache)
                .args(["--no-fork", "--incremental", "-o"])
                .arg(&exe)
                .arg(&object)
                .checked_output();
            if let Some(qemu) = qemu {
                let status = Command::new(qemu).arg(&exe).status().unwrap();
                assert_eq!(status.code(), Some(40 + value), "{status:?}");
            }
        }
        std::fs::remove_file(&exe).unwrap();
    }
}

/// Assembly branches to other sections with `tbz` (±32 KiB) and `cbz`
/// (±1 MiB), and nothing extends those. The slots of an incremental link
/// that cannot be re-placed put their targets out of reach: the link failed,
/// for objects with debug information from the second link on.
#[test]
fn incremental_slots_keep_short_branches_in_reach() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let qemu = ["qemu-aarch64-static", "qemu-aarch64"].into_iter().find(|qemu| available(qemu));
    let t = A::new();
    let lld = t.path("ld.lld");
    let bfd = bald_test_support_base::bald_bfd_executable();
    bald_test_support_lld::stage_elf_linker(&bfd, &lld).unwrap();
    let (exe, cache, map) = (t.path("short"), t.path("cache"), t.path("map"));
    let map = format!("-Map={}", map.display());
    let options: [&[&str]; 4] = [&[&map], &["--emit-relocs"], &["-shared", "-Bsymbolic"], &[]];
    for (linker, options) in [&bfd, &lld].into_iter().flat_map(|linker| options.map(|options| (linker, options))) {
        for (branch, filler) in [("tbz x0, #0, last", 600), ("cbz x0, last", 20000)] {
            for value in [5, 6] {
                let fillers: String =
                    (0..40).map(|i| format!(".section .text.f{i},\"ax\"\n.space {filler}\n")).collect();
                let source = format!(
                    ".globl _start, last\n.hidden last\n.text\n_start: mov x0, #0\n {branch}\n brk #1\n\
                     .cfi_startproc\n nop\n.cfi_endproc\n{fillers}\
                     .section .text.last,\"ax\"\nlast: mov x0, #{value}\n mov x8, #93\n svc #0\n"
                );
                let object = clang_object(&t.path("short.s"), &source, &["-target", "aarch64-linux-gnu"]);
                uncached(linker)
                    .env("BALD_CACHE", &cache)
                    .args(["--no-fork", "--incremental", "-o"])
                    .arg(&exe)
                    .args(options)
                    .arg(&object)
                    .checked_output();
                if let Some(qemu) = qemu.filter(|_| !options.contains(&"-shared")) {
                    let status = Command::new(qemu).arg(&exe).status().unwrap();
                    assert_eq!(status.code(), Some(value), "{branch} {options:?}: {status:?}");
                }
            }
            std::fs::remove_file(&exe).unwrap();
        }
    }
}

/// The exit status of a static program of `source` under QEMU, linked by
/// `linker`; `None` without QEMU.
fn status_of(t: &A, linker: &std::path::Path, options: &[&str], source: &str) -> Option<i32> {
    let object = clang_object(&t.path("program.s"), source, &["-target", "aarch64-linux-gnu"]);
    let exe = t.path("program");
    uncached(linker).args(["--no-fork", "-o"]).arg(&exe).args(options).arg(&object).checked_output();
    let qemu = ["qemu-aarch64-static", "qemu-aarch64"].into_iter().find(|qemu| available(qemu))?;
    Some(Command::new(qemu).arg(&exe).status().unwrap().code().unwrap_or(-1))
}

fn both_linkers(t: &A) -> [std::path::PathBuf; 2] {
    let (bfd, lld) = (bald_test_support_base::bald_bfd_executable(), t.path("ld.lld"));
    bald_test_support_lld::stage_elf_linker(&bfd, &lld).unwrap();
    [bfd, lld]
}

/// GNU as names a local string as its section plus an offset, for a GOT load
/// too. The slot held the section's address plus that offset, though merging
/// had moved the string elsewhere.
#[test]
fn got_slot_of_a_merged_string_follows_the_string() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let t = A::new();
    // "Aaaaaaaa" comes twice, so the last string moves down.
    let source = ".section .rodata.str1.1,\"aMS\",%progbits,1\n.asciz \"Aaaaaaaa\"\n.asciz \"Aaaaaaaa\"\n\
                  .asciz \"Bbbb\"\n.data\n.balign 8\nword: .quad .rodata.str1.1+18\n.text\n.globl _start\n\
                  _start: adrp x1, :got:.rodata.str1.1+18\n ldr x1, [x1, :got_lo12:.rodata.str1.1+18]\n\
                  adrp x2, word\n ldr x2, [x2, :lo12:word]\n ldrb w0, [x1]\n cmp x1, x2\n\
                  b.eq 1f\n mov x0, #1\n1: mov x8, #93\n svc #0\n";
    for linker in both_linkers(&t) {
        if let Some(status) = status_of(&t, &linker, &[], source) {
            assert_eq!(status, i32::from(b'B'), "{}", linker.display());
        }
    }
}

/// An executable turns local-dynamic code into the thread pointer plus the
/// block's offset. TLS aligned to a page or more puts the block past what an
/// unshifted `add` holds, which was refused.
#[test]
fn local_dynamic_code_reaches_a_page_aligned_block() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let t = A::new();
    let linkers = both_linkers(&t);
    for align in [64, 4096, 65536] {
        // LLVM 22 puts the relocations of `.reloc` after all others, so the
        // call, which must follow its address's, is written that way too.
        // No thread pointer is set up: compare the block with local-exec's.
        let source = format!(
            ".section .tdata,\"awT\",%progbits\n.balign {align}\nv: .word 7\n.text\n.globl _start\n\
             _start: .reloc ., R_AARCH64_TLSLD_ADR_PAGE21, v\n adrp x0, 0\n\
             .reloc ., R_AARCH64_TLSLD_ADD_LO12_NC, v\n add x0, x0, #0\n\
             .reloc ., R_AARCH64_CALL26, __tls_get_addr\n bl 0\n nop\n\
             add x0, x0, :dtprel_hi12:v\n add x0, x0, :dtprel_lo12_nc:v\n mrs x1, tpidr_el0\n\
             add x1, x1, :tprel_hi12:v\n add x1, x1, :tprel_lo12_nc:v\n cmp x0, x1\n cset x0, ne\n\
             mov x8, #93\n svc #0\n"
        );
        for linker in &linkers {
            if let Some(status) = status_of(&t, linker, &[], &source) {
                assert_eq!(status, 0, "{} align {align}", linker.display());
            }
        }
    }
}

/// A function that grows moves, and a jump where it was serves its callers.
/// It served a call past the function's entry with cleared bytes: the program
/// crashed. The callers must follow the function, also when an edit adds the
/// first such call.
#[test]
fn moved_function_takes_references_into_it_along() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let qemu = ["qemu-aarch64-static", "qemu-aarch64"].into_iter().find(|qemu| available(qemu));
    let t = A::new();
    let object = |name: &str, source: &str| clang_object(&t.path(name), source, &["-target", "aarch64-linux-gnu"]);
    let note = ".section .note.GNU-stack,\"\",%progbits\n";
    let function = |nops: usize| {
        format!(
            ".globl f\n.type f, %function\n.section .text.f,\"ax\"\nf: .cfi_startproc\n mov x0, #9\n\
             add x0, x0, #1\n{} ret\n.cfi_endproc\n.size f, .-f\n{note}",
            " nop\n".repeat(nops)
        )
    };
    let bodies = [
        (" bl f+4\n", ""),
        (" adrp x9, f+4\n add x9, x9, :lo12:f+4\n blr x9\n", ""),
        (" adrp x9, w\n ldr x9, [x9, :lo12:w]\n blr x9\n", ".data\n.balign 8\nw: .quad f+4\n"),
    ];
    for linker in both_linkers(&t) {
        for (call, data) in bodies {
            let caller = |call: &str| {
                format!(
                    ".text\n.globl _start\n_start: .cfi_startproc\n mov x0, #2\n{call} mov x8, #93\n svc #0\n\
                     .cfi_endproc\n{data}{note}"
                )
            };
            let exe = t.path("moved");
            let cache = t.path("cache");
            // The first call comes with the third link; the function moves twice more.
            for (step, nops) in [(0, 0), (0, 40), (1, 40), (1, 90), (1, 200)] {
                let main = object("main.s", &caller(if step == 0 { " bl f\n" } else { call }));
                let f = object("f.s", &function(nops));
                uncached(&linker)
                    .env("BALD_CACHE", &cache)
                    .args(["--no-fork", "--incremental", "--eh-frame-hdr", "-o"])
                    .arg(&exe)
                    .args([&main, &f])
                    .checked_output();
                if let Some(qemu) = qemu {
                    let status = Command::new(qemu).arg(&exe).status().unwrap();
                    assert_eq!(status.code(), Some(if step == 0 { 10 } else { 3 }), "{call} {nops}: {status:?}");
                }
            }
            std::fs::remove_file(&exe).unwrap();
        }
    }
}

/// A jump table of 16-bit distances to code, and a 16-bit distance to data.
/// Neither the slots of an incremental link nor the room it leaves may take
/// them out of reach: from the second link on, the link failed.
#[test]
fn incremental_layout_keeps_sixteen_bit_distances_in_reach() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let qemu = ["qemu-aarch64-static", "qemu-aarch64"].into_iter().find(|qemu| available(qemu));
    let t = A::new();
    let (exe, cache, map) = (t.path("table"), t.path("cache"), t.path("map"));
    let map = format!("-Map={}", map.display());
    let table = " adrp x1, table\n add x1, x1, :lo12:table\n ldrsh x2, [x1, #2]\n add x2, x2, x1\n br x2\n";
    let distance = "1: adr x1, 1b\n movz x2, #:prel_g0:word+4\n add x1, x1, x2\n ldr w0, [x1]\n b last\n";
    for linker in both_linkers(&t) {
        for options in [&[map.as_str()][..], &["--emit-relocs"], &[]] {
            for (code, filler) in [(table, 20000), (distance, 0)] {
                for value in [5, 6] {
                    let source = format!(
                        ".globl _start\n.text\n_start: .cfi_startproc\n{code} brk #1\ntwo: mov w0, #{value}\n\
                         last: mov x8, #93\n svc #0\n.cfi_endproc\n.section .text.big,\"ax\"\n.space {filler}\n\
                         .section .rodata,\"a\"\n.p2align 2\ntable: .hword _start-table, two-table\n\
                         .data\nword: .word {value}\n"
                    );
                    let object = clang_object(&t.path("table.s"), &source, &["-target", "aarch64-linux-gnu"]);
                    uncached(&linker)
                        .env("BALD_CACHE", &cache)
                        .args(["--no-fork", "--incremental", "-z", "max-page-size=4096", "-o"])
                        .arg(&exe)
                        .args(options)
                        .arg(&object)
                        .checked_output();
                    if let Some(qemu) = qemu {
                        let status = Command::new(qemu).arg(&exe).status().unwrap();
                        assert_eq!(status.code(), Some(value), "{options:?} {code}: {status:?}");
                    }
                }
                std::fs::remove_file(&exe).unwrap();
            }
        }
    }
}

/// An edit that moves a function is patched into the output. The patch left
/// out what is not loaded: SystemTap's probe notes kept the old address, and
/// a section an object gained or lost was not in, or still in, the output.
#[test]
fn patched_outputs_have_the_unloaded_sections_of_a_fresh_link() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let t = A::new();
    // Without the note an edit links in full.
    let object = |name: &str, source: &str| {
        let source = format!("{source}\n.section .note.GNU-stack,\"\",%progbits\n");
        clang_object(&t.path(name), &source, &["-target", "aarch64-linux-gnu"])
    };
    let main = object("main.s", ".text\n.globl _start\n_start: .cfi_startproc\n bl f\n ret\n.cfi_endproc\n");
    let (exe, cache) = (t.path("meta"), t.path("cache"));
    for linker in both_linkers(&t) {
        for (step, (meta, nops)) in
            [("", 0), ("", 0), ("first", 60), ("longer", 60), ("longer", 200), ("", 200)].into_iter().enumerate()
        {
            let section = match meta {
                "" => String::new(),
                meta => format!(".section .meta,\"\",%progbits\n.asciz \"{meta}\"\n.balign 8\n.quad probe\n"),
            };
            let f = object(
                "f.s",
                &format!(
                    ".section .text.f,\"ax\"\n.globl f\n.type f, %function\nf: .cfi_startproc\n{}\
                     .globl probe\nprobe: ret\n.cfi_endproc\n.size f, .-f\n{section}",
                    " nop\n".repeat(nops)
                ),
            );
            uncached(&linker)
                .env("BALD_CACHE", &cache)
                .args(["--no-fork", "--incremental", "-o"])
                .arg(&exe)
                .args([&main, &f])
                .checked_output();
            let bytes = std::fs::read(&exe).unwrap();
            let has = |text: &str| bytes.windows(text.len() + 1).position(|w| w == [text.as_bytes(), b"\0"].concat());
            for text in ["first", "longer"] {
                assert_eq!(has(text).is_some(), text == meta, "{step}: {text}");
            }
            if let Some(at) = has(meta).filter(|_| !meta.is_empty()) {
                let probe = bald_test_support_base::elf_tools::sym_addr(&exe, "probe");
                let words = at + meta.len() + 1..at + meta.len() + 16;
                assert!(words.into_iter().any(|at| bytes[at..at + 8] == probe.to_le_bytes()), "{step}: {probe:#x}");
            }
        }
        std::fs::remove_file(&exe).unwrap();
    }
}

/// Objects may bound a section of their own with a first and a last entry.
/// An object whose part of it grew was patched in elsewhere: the program
/// read what the edit had left between the bounds, and crashed.
#[test]
fn table_between_two_objects_keeps_its_bounds_after_an_edit() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let qemu = ["qemu-aarch64-static", "qemu-aarch64"].into_iter().find(|qemu| available(qemu));
    let t = A::new();
    // Without the note an edit links in full.
    let object = |name: &str, source: &str| {
        let source = format!("{source}\n.section .note.GNU-stack,\"\",%progbits\n");
        clang_object(&t.path(name), &source, &["-target", "aarch64-linux-gnu"])
    };
    let part = |name: &str, body: &str| object(name, &format!(".section .cmds,\"a\"\n.balign 8\n{body}"));
    let main = object(
        "main.s",
        ".text\n.globl _start\n_start: .cfi_startproc\n adrp x1, first\n add x1, x1, :lo12:first\n\
         adrp x2, last\n add x2, x2, :lo12:last\n mov x0, #0\n1: cmp x1, x2\n b.eq 2f\n ldr x3, [x1], #8\n\
         add x0, x0, x3\n b 1b\n2: mov x8, #93\n svc #0\n.cfi_endproc\n",
    );
    let first = part("first.s", ".globl first\nfirst:\n");
    let last = part("last.s", ".globl last\nlast: .quad 0\n");
    let (exe, cache) = (t.path("bounds"), t.path("cache"));
    for linker in both_linkers(&t) {
        for (entries, sum) in [(".quad 1\n", 1), (".quad 1\n", 1), (".quad 1, 2, 4\n", 7), (".quad 8\n", 8), ("", 0)] {
            let middle = part("middle.s", entries);
            uncached(&linker)
                .env("BALD_CACHE", &cache)
                .args(["--no-fork", "--incremental", "-o"])
                .arg(&exe)
                .args([&main, &first, &middle, &last])
                .checked_output();
            if let Some(qemu) = qemu {
                let status = Command::new(qemu).arg(&exe).status().unwrap();
                assert_eq!(status.code(), Some(sum), "{entries}: {status:?}");
            }
        }
        std::fs::remove_file(&exe).unwrap();
    }
}

/// Assembly may split code over sections, of one object or of two, and run
/// on from one into the next. Slots parted them, and a patch moved the
/// second away: the program ran into the filler between them.
#[test]
fn code_that_runs_on_into_the_next_section_stays_next_to_it() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let Some(qemu) = ["qemu-aarch64-static", "qemu-aarch64"].into_iter().find(|qemu| available(qemu)) else {
        eprintln!("skipping: needs qemu-aarch64-static and qemu-aarch64");
        return;
    };
    let t = A::new();
    // Without the note an edit links in full.
    let object = |name: &str, source: &str| {
        let source = format!("{source}\n.section .note.GNU-stack,\"\",%progbits\n");
        clang_object(&t.path(name), &source, &["-target", "aarch64-linux-gnu"])
    };
    let first = |nops: usize| {
        let nops = " nop\n".repeat(nops);
        format!(".text\n.globl _start\n_start: .cfi_startproc\n{nops} mov w0, #40\n.cfi_endproc\n")
    };
    let second = |section: &str, nops: usize| {
        let nops = " nop\n".repeat(nops);
        format!(
            "{section}\n.globl part\n.type part, %function\npart: .cfi_startproc\n{nops} add w0, w0, #2\n\
             mov x8, #93\n svc #0\n ret\n.cfi_endproc\n.size part, .-part\n"
        )
    };
    let (exe, cache) = (t.path("runs-on"), t.path("cache"));
    for linker in both_linkers(&t) {
        for (split, options) in [(false, &[][..]), (false, &["--emit-relocs"]), (true, &[]), (true, &["--emit-relocs"])]
        {
            for (before, after) in [(0, 0), (0, 0), (40, 0), (40, 60), (1, 200), (1, 1)] {
                let objects = if split {
                    vec![object("a.s", &first(before)), object("b.s", &second(".text", after))]
                } else {
                    let source = first(before) + &second(".section .text.part,\"ax\"", after);
                    vec![object("whole.s", &source)]
                };
                uncached(&linker)
                    .env("BALD_CACHE", &cache)
                    .args(["--no-fork", "--incremental", "--eh-frame-hdr", "-o"])
                    .arg(&exe)
                    .args(options)
                    .args(&objects)
                    .checked_output();
                let status = Command::new(qemu).arg(&exe).status().unwrap();
                assert_eq!(status.code(), Some(42), "{split} {options:?} {before} {after}: {status:?}");
            }
            std::fs::remove_file(&exe).unwrap();
        }
    }
}

/// The room an incremental link leaves for patches may not fit the addresses
/// options give sections, or a script's regions, addresses and assertions:
/// the image is laid out again without it.
#[test]
fn incremental_links_fit_the_addresses_and_regions_given() {
    skip_unless!(tools(), "skipping: tools unavailable");
    let Some(qemu) = ["qemu-aarch64-static", "qemu-aarch64"].into_iter().find(|qemu| available(qemu)) else {
        eprintln!("skipping: needs qemu-aarch64-static and qemu-aarch64");
        return;
    };
    let t = A::new();
    let object = |nops: usize| {
        let parts: String = (0..40)
            .map(|i| {
                let nops = " nop\n".repeat(if i == 7 { nops } else { 60 });
                format!(
                    ".section .text.f{i},\"ax\"\n.globl f{i}\n.type f{i}, %function\nf{i}: .cfi_startproc\n{nops} \
                     ret\n.cfi_endproc\n.size f{i}, .-f{i}\n"
                )
            })
            .collect();
        let source = format!(
            ".text\n.globl _start\n_start: .cfi_startproc\n bl f7\n adrp x1, value\n ldr w0, [x1, :lo12:value]\n \
             mov x8, #93\n svc #0\n ret\n.cfi_endproc\n{parts}.data\nvalue: .word 42\n.section .rodata\n.word 1\n\
             .section .note.GNU-stack,\"\",%progbits\n"
        );
        clang_object(&t.path("placed.s"), &source, &["-target", "aarch64-linux-gnu"])
    };
    // 40 functions of 244 bytes, and 60 more nops at most; the region has no
    // space for an .eh_frame_hdr either, which nobody asked for.
    let text = "*(.text .text.*)";
    let rest = ". = 0x420000; .eh_frame : { *(.eh_frame) } .rodata : { *(.rodata) } .data : { *(.data) }";
    let scripts = [
        format!(
            "MEMORY {{ F (rx) : ORIGIN = 0x400000, LENGTH = 0x2780\n R (rw) : ORIGIN = 0x420000, LENGTH = 0x4000 }}\n\
             SECTIONS {{ .text : {{ {text} }} >F\n .eh_frame : {{ *(.eh_frame) }} >R\n .rodata : {{ *(.rodata) }} >R\n \
             .data : {{ *(.data) }} >R\n }}"
        ),
        format!("SECTIONS {{ .text 0x400000 : {{ {text} . = 0x2c00; }} {rest} }}"),
        format!("SECTIONS {{ .text 0x400000 : {{ {text} }} ASSERT(SIZEOF(.text) < 0x2c00, \"big\") {rest} }}"),
        format!("SECTIONS {{ .text 0x400000 : {{ {text} }} .fixed 0x402c00 : {{ QUAD(1) }} {rest} }}"),
    ];
    for (i, script) in scripts.iter().enumerate() {
        std::fs::write(t.path(&format!("{i}.ld")), script).unwrap();
    }
    let paths: Vec<_> = (0..scripts.len()).map(|i| format!("-T{}", t.path(&format!("{i}.ld")).display())).collect();
    let (exe, cache) = (t.path("placed"), t.path("cache"));
    for linker in both_linkers(&t) {
        let mut links = vec![
            vec!["-Ttext=0x410000", "-Tdata=0x420000", "--eh-frame-hdr"],
            vec!["-Ttext=0x410000", "-Tdata=0x420000"],
        ];
        // LLD maps `.fixed` over the page of the code, without execution.
        let shared = usize::from(linker.ends_with("ld.lld"));
        links.extend(paths[..paths.len() - shared].iter().map(|path| vec![path.as_str()]));
        for options in links {
            for nops in [60, 60, 61, 120, 2] {
                uncached(&linker)
                    .env("BALD_CACHE", &cache)
                    .args(["--no-fork", "--incremental", "-o"])
                    .arg(&exe)
                    .args(&options)
                    .arg(object(nops))
                    .checked_output();
                let status = Command::new(qemu).arg(&exe).status().unwrap();
                assert_eq!(status.code(), Some(42), "{options:?} {nops}: {status:?}");
            }
            std::fs::remove_file(&exe).unwrap();
        }
    }
}
