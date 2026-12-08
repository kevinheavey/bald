//! Relocations and output contents: overflow checks, GOT relaxation,
//! `--emit-relocs`, merged strings, compressed debug input, IFUNC and PLT
//! code on other targets, and emulation checks.

use super::*;

/// A shared object's `.far` section placed 4 GiB above `.text`, holding the
/// hidden `foo` and the local `local`.
const FAR: &[&str] = &["-shared", "--section-start=.text=0x10000", "--section-start=.far=0x100000000"];

/// Gold PR 18609: relaxing `movq foo@GOTPCREL(%rip)` to `lea foo(%rip)`
/// did not check that `foo` is within ±2 GiB, so the `lea` pointed
/// elsewhere. The link must fail cleanly or every `lea` must reach its
/// symbol.
#[test]
fn pr_18609_gotpcrel_relaxation_checks_range() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "x",
        "\t.section .far,\"aw\",@progbits\n\t.hidden foo\n\t.globl foo\nfoo:\n\t.byte 20\nlocal:\n\t.byte 20\n\
         \t.text\n\t.globl bar\n\t.type bar, @function\nbar:\n\tmovq foo@GOTPCREL(%rip), %rax\n\
         \tmovq local@GOTPCREL(%rip), %rax\n",
    );
    let out = f.gold(&[FAR, &["x.o", "-o", "x.so"]].concat());
    if !out.status.success() {
        rejected(&out, "far GOTPCREL");
        return;
    }
    let far = f.section("x.so", ".far").expect(".far").0;
    let disasm = f.objdump(&["-dw", "-j", ".text"], "x.so");
    for (line, target) in disasm.lines().filter(|line| line.contains("lea ")).zip([far, far + 1]) {
        assert!(line.contains(&format!("# {target:x} ")), "lea does not reach {target:#x}: {line}");
    }
}

/// Gold PR 18695: R_X86_64_PC32 (and other 32-bit relocations) had no
/// overflow check, so `lea foo(%rip)` to a symbol 4 GiB away linked
/// silently. It must be rejected as GNU ld rejects it.
#[test]
fn pr_18695_pc32_overflow_is_an_error() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "x",
        "\t.section .far,\"aw\",@progbits\n\t.hidden foo\n\t.globl foo\nfoo:\n\t.byte 20\n\
         \t.text\n\t.globl bar\n\t.type bar, @function\nbar:\n\tlea foo(%rip), %rax\n",
    );
    let text = rejected(&f.gold(&[FAR, &["x.o", "-o", "x.so"]].concat()), "PC32 overflow");
    assert!(text.contains("foo"), "{text}");
}

/// Gold PR 18780: ARM PLT entries reach the GOT only within 256 MiB, and
/// gold asserted ("internal error in do_fill_plt_entry") beyond that. With
/// `.got.plt` 768 MiB above `.plt`, the link must succeed with working PLT
/// code (or fail cleanly).
#[test]
fn pr_18780_arm_plt_reaches_distant_got() {
    let sysroot = "/usr/arm-linux-gnueabihf";
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) else { return };
    if !Path::new(sysroot).is_dir() {
        eprintln!("skipping: no {sysroot}");
        return;
    }
    let cc = "arm-linux-gnueabihf-gcc";
    f.cc(cc, "lib.c", "int ext(void) { return 42; }\n", &["-fPIC"]);
    f.run_ok(cc, &["-shared", "lib.o", "-o", "libext.so"]);
    f.cc(cc, "main.c", "int ext(void);\nint main(void) { return ext(); }\n", &["-fPIC"]);
    let out = f.driver_link(
        cc,
        &[
            "main.o",
            "-L.",
            "-lext",
            "-o",
            "t",
            "-Wl,--section-start=.plt=0x20000",
            "-Wl,--section-start=.text=0x21000",
            "-Wl,--section-start=.got.plt=0x30000000",
        ],
    );
    if !out.status.success() {
        rejected(&out, "distant ARM GOT");
        return;
    }
    let plt = f.section("t", ".plt").expect(".plt").0;
    let got = f.section("t", ".got.plt").expect(".got.plt").0;
    assert!(got - plt > 0x1000_0000, ".plt {plt:#x} .got.plt {got:#x}");
    let run = f.command("qemu-arm-static").args(["-L", sysroot, "t"]).env("LD_LIBRARY_PATH", f.dir()).output().unwrap();
    assert_eq!(run.status.code(), Some(42), "{}", stderr(&run));
}

/// Gold PR 18845: `--emit-relocs` together with `--icf` hit "internal
/// error in do_layout". The link must succeed, fold the identical
/// functions, keep `.rela.text` and run.
#[test]
fn pr_18845_emit_relocs_with_icf() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "test.c",
        "int f1(int x) { return x * 3 + 1; }\nint f2(int x) { return x * 3 + 1; }\n\
         int main(void) { return (f1(1) == 4 && f2(1) == 4) ? 0 : 1; }\n",
        &["-O1", "-ffunction-sections"],
    );
    for icf in ["safe", "all"] {
        f.driver_link_ok("gcc", &["-Wl,--emit-relocs", &format!("-Wl,--icf={icf}"), "test.o", "-o", "t"]);
        assert!(f.readelf(&["-S"], "t").contains(".rela.text"), "--icf={icf}");
        assert!(f.exec("t").status.success(), "--icf={icf}");
    }
    assert_eq!(f.symbol("t", "f1"), f.symbol("t", "f2"), "--icf=all did not fold");
}

/// Gold PR 18846: with `--emit-relocs`, relocations rewritten against an
/// output section symbol got the absolute section address added into the
/// addend. Section symbol value plus addend must equal the target address.
#[test]
fn pr_18846_emit_relocs_section_symbol_addend() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("pad", "\t.bss\n\t.zero 0x40\n");
    f.asm(
        "t",
        "\t.text\n\t.globl _start\n_start:\n\tmovl $target, %eax\n\tret\n\t.data\n\t.quad target\n\
         \t.bss\n\t.zero 0x80\ntarget:\n\t.zero 8\n",
    );
    f.gold_ok(&["--emit-relocs", "pad.o", "t.o", "-o", "t"]);
    let data = f.section_bytes("t", ".data");
    let target = u64::from_le_bytes(data[..8].try_into().unwrap());
    let relocs = f.readelf(&["-r"], "t");
    let mut seen = 0;
    for line in relocs.lines().filter(|line| line.contains("R_X86_64_")) {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let value = u64::from_str_radix(fields[3], 16).unwrap();
        let addend = u64::from_str_radix(fields[6], 16).unwrap();
        assert_eq!(value + addend, target, "{line}");
        seen += 1;
    }
    assert_eq!(seen, 2, "{relocs}");
}

/// Gold PR 18855: SPARC R_SPARC_GOTDATA_OP_HIX22/LOX10/OP ignored the
/// addend when relaxed, so `str+8` became `str`. The static program loads
/// the byte at `str+8` and exits with it ('i').
#[test]
fn pr_18855_sparc_gotdata_op_keeps_addend() {
    let Some(f) = Fixture::new(&["llvm-mc", "qemu-sparc64-static"]) else { return };
    f.write(
        "t.s",
        "\t.section .rodata\n\t.byte 0\nstr:\n\t.asciz \"abcdefghijklmnop\"\n\t.text\n\t.globl _start\n\
         \t.type _start,#function\n_start:\n\tsethi %hi(_GLOBAL_OFFSET_TABLE_), %l7\n\
         \tor %l7, %lo(_GLOBAL_OFFSET_TABLE_), %l7\n\t.reloc ., R_SPARC_GOTDATA_OP_HIX22, str+8\n\tsethi 0, %g1\n\
         \t.reloc ., R_SPARC_GOTDATA_OP_LOX10, str+8\n\txor %g1, 0, %g1\n\t.reloc ., R_SPARC_GOTDATA_OP, str+8\n\
         \tldx [%l7 + %g1], %o0\n\tldub [%o0], %o0\n\tmov 1, %g1\n\tta 0x6d\n",
    );
    f.run_ok("llvm-mc", &["-triple=sparcv9-linux-gnu", "-filetype=obj", "t.s", "-o", "t.o"]);
    f.gold_ok(&["-static", "t.o", "-o", "t"]);
    let run = f.command("qemu-sparc64-static").arg(f.path("t")).output().unwrap();
    assert_eq!(run.status.code(), Some(i32::from(b'i')), "{}", stderr(&run));
}

/// Gold PR 18959: an empty string in a `.rodata.str1.2` merge section lost
/// its 2-byte alignment. Both strings must stay aligned and intact.
#[test]
fn pr_18959_empty_merged_string_keeps_alignment() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "t",
        ".section .rodata.str1.2, \"aMS\",@progbits,1\n.balign 2\n.global a\na:\n.asciz \"ab\"\n\
         .balign 2\n.global b\nb:\n.asciz \"\"\n",
    );
    f.gold_ok(&["t.o", "-shared", "-o", "t.so"]);
    let (a, b) = (f.symbol("t.so", "a").unwrap(), f.symbol("t.so", "b").unwrap());
    assert!(a % 2 == 0 && b % 2 == 0, "a={a:#x} b={b:#x}");
    let (addr, offset, _) = f.section("t.so", ".rodata").expect(".rodata");
    let bytes = std::fs::read(f.path("t.so")).unwrap();
    let at = |sym: u64| (sym - addr + offset) as usize;
    assert_eq!(&bytes[at(a)..at(a) + 3], b"ab\0");
    assert_eq!(bytes[at(b)], 0);
}

/// Gold PR 19042: a static link of PIC AArch64 code taking a local IFUNC's
/// address through the GOT (R_AARCH64_ADR_GOT_PAGE / LD64_GOT_LO12_NC)
/// failed with "unsupported reloc 311/312" (gold's ifuncmain7picstatic).
/// The program must link and run.
#[test]
fn pr_19042_aarch64_static_pic_local_ifunc_got() {
    let sysroot = "/usr/aarch64-linux-gnu";
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else { return };
    let cc = "aarch64-linux-gnu-gcc";
    f.cc(
        cc,
        "t.c",
        "#include <stdlib.h>\nextern int foo (void);\nstatic int one (void) { return -30; }\n\
         static void * __attribute__ ((used)) foo_ifunc (void) __asm__ (\"foo\");\n\
         __asm__(\".type foo, %gnu_indirect_function\");\n\
         static void * __attribute__ ((used)) foo_ifunc (void) { return (void *) one; }\n\
         typedef int (*foo_p) (void);\nfoo_p foo_ptr = foo;\n\
         __attribute__ ((noinline)) foo_p get_foo_p (void) { return foo_ptr; }\n\
         __attribute__ ((noinline)) foo_p get_foo (void) { return foo; }\n\
         int main (void)\n{\n  foo_p p = get_foo ();\n  if (p != foo || p () != -30) abort ();\n\
         \x20 p = get_foo_p ();\n  if (p != foo || p () != -30) abort ();\n\
         \x20 if (foo_ptr != foo || foo_ptr () != -30 || foo () != -30) abort ();\n  return 0;\n}\n",
        &["-O2", "-fPIC"],
    );
    assert!(f.readelf(&["-r"], "t.o").contains("R_AARCH64_ADR_GOT_PAGE"));
    f.driver_link_ok(cc, &["-static", "t.o", "-o", "t"]);
    let run = f.qemu("qemu-aarch64-static", sysroot, "t");
    assert!(run.status.success(), "{:?} {}", run.status, stderr(&run));
}

/// Gold PR 19060: gold read the 64-bit compression header's `ch_type` as 8
/// bytes, so a section whose reserved word was not zero (as in the
/// reporter's GCC output) "could not decompress". The reserved word must be
/// ignored: `-r` must link and the debug info must still read back.
#[test]
fn pr_19060_compression_header_reserved_word_is_ignored() {
    let Some(f) = Fixture::native(&["gcc", "objcopy"]) else { return };
    f.cc("gcc", "t.c", "int x = 1;\nint main(void) { return x; }\n", &["-g"]);
    f.run_ok("objcopy", &["--compress-debug-sections=zlib-gabi", "t.o", "z.o"]);
    let mut bytes = std::fs::read(f.path("z.o")).unwrap();
    let mut patched = 0;
    for shdr in elf64_sections(&bytes).into_iter().filter(|s| s.flags & 0x800 != 0) {
        bytes[shdr.offset + 4..shdr.offset + 8].copy_from_slice(b"128 ");
        patched += 1;
    }
    assert!(patched > 0, "no SHF_COMPRESSED sections");
    std::fs::write(f.path("r.o"), bytes).unwrap();
    f.gold_ok(&["-r", "-o", "out.o", "r.o"]);
    let info = f.readelf(&["--debug-dump=info"], "out.o");
    // readelf prints `: x` or, in newer binutils, `: (string) x`.
    let names_x = info.lines().any(|line| line.contains("DW_AT_name") && line.trim_end().ends_with(" x"));
    assert!(names_x, "{info}");
}

/// Gold PR 19119: gold ignored `-m`, accepting a bogus emulation and
/// linking i386 input under `-m elf_x86_64`. Both must be rejected cleanly,
/// as GNU ld rejects them.
#[test]
fn pr_19119_bogus_or_mismatched_emulation_is_rejected() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas("as", "x", "\t.text\n\t.type _start,\"function\"\n\t.global _start\n_start:\n\tret\n", &["--32"]);
    let text = rejected(&f.gold(&["-m", "elf_foobar", "-o", "x", "x.o"]), "-m elf_foobar");
    assert!(text.contains("elf_foobar"), "{text}");
    rejected(&f.gold(&["-m", "elf_x86_64", "-o", "x", "x.o"]), "i386 input with -m elf_x86_64");
}

/// Gold PR 19163: AArch64 `--no-apply-dynamic-relocs` (added for Android
/// loaders that add the stored value to the addend) must leave zeros at the
/// targets of dynamic RELA relocations.
#[test]
fn pr_19163_aarch64_no_apply_dynamic_relocs_zeroes_targets() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as"]) else { return };
    f.gas(
        "aarch64-linux-gnu-as",
        "t",
        "\t.data\n\t.globl ptr, gsym\nptr:\n\t.quad local_target\n\t.quad gsym+4\n\t.quad ext_sym\n\
         gsym:\nlocal_target:\n\t.quad 0\n",
        &[],
    );
    f.gold_ok(&["-shared", "t.o", "-o", "applied.so"]);
    assert_ne!(f.section_bytes("applied.so", ".data")[..8], [0; 8], "RELATIVE target not applied by default");
    f.gold_ok(&["-shared", "--no-apply-dynamic-relocs", "t.o", "-o", "t.so"]);
    let relocs = f.readelf(&["-r"], "t.so");
    assert_eq!(relocs.matches("R_AARCH64_").count(), 3, "{relocs}");
    assert_eq!(f.section_bytes("t.so", ".data")[..24], [0; 24], "{relocs}");
}
