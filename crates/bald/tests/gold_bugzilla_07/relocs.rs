//! Relocation processing: ARM Thumb branches and IFUNCs, i386 GOTOFF,
//! x86-64 TLS and the large code model.

use super::*;

/// Gold PR 16085: a Thumb `b.w` to a global `STT_NOTYPE` label in Thumb
/// code was treated as a branch to ARM code, so gold routed it through a
/// Thumb-to-ARM stub (`bx pc; nop; b target`) and the target then ran in
/// ARM state. The branch must go straight to the Thumb label and the
/// program must run.
#[test]
fn pr_16085_thumb_branch_to_notype_symbol_stays_thumb() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objdump", "qemu-arm-static"]) else {
        return;
    };
    let src = r#"
	.syntax unified
	.arch armv7-a
	.text
	.global _start
	.thumb
	.thumb_func
	.type _start, %function
_start:
	b target
	.global target
	.thumb
target:
	movs r0, #0
	movs r7, #1
	svc #0
	.size _start, .-_start
	.section .text.arm,"ax",%progbits
	.arm
	.global armfn
	.type armfn, %function
armfn:
	bx lr
"#;
    f.gas("arm-linux-gnueabihf-as", "t", src, &[]);
    f.gold_ok(&["t.o", "-o", "t"]);
    let target = f.symbol("t", "target").expect("target");
    let dis = f.stdout("arm-linux-gnueabihf-objdump", &["-d", "t"]);
    let branch = dis.lines().find(|line| line.contains("b.w")).unwrap_or_else(|| panic!("{dis}"));
    assert!(branch.contains(&format!("{target:x} <target>")), "branch must go to target directly:\n{dis}");
    let run = f.qemu("qemu-arm-static", "/usr/arm-linux-gnueabihf", "t");
    assert_eq!(run.status.code(), Some(0), "{run:?}");
}

/// Gold PR 16111: an i386 `R_386_GOTOFF` reference to an undefined symbol
/// (a static member of a class in an anonymous namespace that was never
/// defined) linked into a shared library without a diagnostic, and the
/// program crashed at run time. The link must fail and name the symbol.
#[test]
fn pr_16111_i386_gotoff_to_undefined_symbol_is_diagnosed() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let src = r#"
class Dynlib { public: static void staticMethod(); };
namespace {
class Hidden { public: static int staticData; };
// missing: int Hidden::staticData;
}
void Dynlib::staticMethod() { Hidden::staticData = 42; }
"#;
    f.cc("g++", "Dynlib.cpp", src, &["-m32", "-fPIC"]);
    let text = rejected(
        &f.gold(&["-shared", "-m", "elf_i386", "-soname", "libdynlib.so.1", "Dynlib.o", "-o", "libdynlib.so"]),
        "GOTOFF to an undefined symbol",
    );
    assert!(text.contains("_ZN12_GLOBAL__N_16Hidden10staticDataE"), "{text}");
}

/// Gold PR 16728: a hidden `__thread` variable of a shared library kept its
/// symbol in the `R_X86_64_DTPMOD64`/`DTPOFF64` dynamic relocations, so
/// the dynamic linker failed with "symbol not found". The relocations must
/// not refer to the hidden symbol, it must not be dynamic, and a program
/// using the library must run.
#[test]
fn pr_16728_hidden_tls_symbol_not_in_dynamic_relocs() {
    let Some(f) = Fixture::native(&["gcc", "g++"]) else { return };
    let lib = "#pragma GCC visibility push(hidden)\n__thread int foo;\n#pragma GCC visibility pop\n\
               int bar() { return foo == 1; }\n";
    f.cc("g++", "dso_tls_hidden.cc", lib, &["-fPIC"]);
    f.gold_ok(&["-shared", "dso_tls_hidden.o", "-o", "libfoo.so"]);
    let relocs = f.readelf(&["-r"], "libfoo.so");
    assert!(!relocs.contains("foo"), "dynamic relocations name the hidden TLS symbol:\n{relocs}");
    let dynsyms = f.readelf(&["--dyn-syms"], "libfoo.so");
    assert!(!dynsyms.lines().any(|line| line.ends_with(" foo")), "{dynsyms}");
    f.cc("gcc", "main.c", "int _Z3barv(void);\nint main(void) { return _Z3barv(); }\n", &[]);
    f.driver_link_ok("gcc", &["main.o", "-L.", "-lfoo", "-o", "main"]);
    let run = f.exec("main");
    assert_eq!(run.status.code(), Some(0), "{}", stderr(&run));
}

/// Gold PR 16773: an `R_X86_64_TPOFF32` against the `.tdata` section
/// symbol (plus an offset) used the section's address instead of its
/// offset in the TLS segment, and the program crashed. It must read the
/// right TLS word.
#[test]
fn pr_16773_tpoff32_against_tdata_section_symbol() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.asm("other", "\t.section .tdata,\"awT\",@progbits\n\t.globl other\nother:\t.quad 7, 8\n");
    let main = "\t.section .tdata,\"awT\",@progbits\n\t.long 55\n\t.long 42\n\t.text\n\t.globl main\n\
                \t.type main,@function\nmain:\n\tmovl %fs:.tdata@tpoff+4, %eax\n\tret\n";
    f.asm("test", main);
    let relocs = f.readelf(&["-r"], "test.o");
    assert!(relocs.contains("R_X86_64_TPOFF32") && relocs.contains(".tdata + 4"), "{relocs}");
    f.driver_link_ok("gcc", &["other.o", "test.o", "-o", "test"]);
    assert_eq!(f.exec("test").status.code(), Some(42));
}

/// Gold PR 16794: gold ignored the implicit addend of an i386
/// `R_386_GOTOFF` against a string merge section symbol
/// (`(.rodata.str1.1+4)@GOTOFF`), so after merging the strings of two
/// objects the references pointed at the wrong strings. Each reference
/// must still reach its string.
#[test]
fn pr_16794_i386_gotoff_addend_into_merged_strings() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    bald_test_support_host_tools::skip_unless!(f.m32("gcc"));
    let prologue = "\tpushl %ebp\n\tmovl %esp, %ebp\n\tpushl %ebx\n\tsubl $20, %esp\n\tcalll .L1$pb\n.L1$pb:\n\
                    \tpopl %ebx\n.Ltmp1:\n\taddl $_GLOBAL_OFFSET_TABLE_+(.Ltmp1-.L1$pb), %ebx\n";
    let put = |offset: u32| {
        format!("\tleal (.rodata.str1.1+{offset})@GOTOFF(%ebx), %ecx\n\tmovl %ecx, (%esp)\n\tcalll puts@plt\n")
    };
    let epilogue = "\taddl $20, %esp\n\tpopl %ebx\n\tpopl %ebp\n\tretl\n";
    let test1 = format!(
        "\t.section .rodata.str1.1,\"aMS\",@progbits,1\n\t.asciz \"111\"\n\t.asciz \"222\"\n\t.asciz \"---\"\n\
         \t.text\n\t.global main\nmain:\n{prologue}{}{}{}\tcalll test_func_2\n{epilogue}",
        put(0),
        put(4),
        put(8)
    );
    let test2 = format!(
        "\t.section .rodata.str1.1,\"aMS\",@progbits,1\n\t.asciz \"111\"\n\t.asciz \"---\"\n\
         \t.text\n\t.global test_func_2\ntest_func_2:\n{prologue}{}{}{epilogue}",
        put(0),
        put(4)
    );
    f.gas("as", "test1", &test1, &["--32"]);
    f.gas("as", "test2", &test2, &["--32"]);
    for opt in ["-O0", "-O2"] {
        let exe = format!("test{opt}");
        f.driver_link_ok("gcc", &["-m32", &format!("-Wl,{opt}"), "test1.o", "test2.o", "-o", &exe]);
        let run = f.exec(&exe);
        assert_eq!(stdout(&run), "111\n222\n---\n111\n---\n", "{opt}: {}", stderr(&run));
    }
}

/// Gold PR 16870: with `-fpie -mcmodel=large`, an `R_X86_64_PLTOFF64`
/// fell through into the next case and hit an internal error in
/// `relocate`. A large-model PIE using external data and a function from
/// a shared library must link and run.
#[test]
fn pr_16870_large_model_pie_external_data_and_function() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib.c", "int foo = 30;\nint bar(void) { return 12; }\n", &["-fPIC"]);
    f.driver_link_ok("gcc", &["-shared", "lib.o", "-o", "libfb.so"]);
    let src = "extern int foo;\nextern int bar();\nint main () { return foo + bar(); }\n";
    f.cc("gcc", "foo.c", src, &["-fpie", "-mcmodel=large"]);
    let relocs = f.readelf(&["-r"], "foo.o");
    assert!(relocs.contains("R_X86_64_PLTOFF64") && relocs.contains("R_X86_64_GOT64"), "{relocs}");
    f.driver_link_ok("gcc", &["-pie", "foo.o", "-L.", "-lfb", "-o", "foo"]);
    let run = f.exec("foo");
    assert_eq!(run.status.code(), Some(42), "{}", stderr(&run));
}

/// Gold PR 16945: with `-fpie -mcmodel=large`, the `R_X86_64_GOT64` GOT
/// offset was computed as an unsigned 32-bit value, so a hello-world
/// program crashed loading `stdout` from the GOT. It must run.
#[test]
fn pr_16945_large_model_pie_got64_offset() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let src = "#include <stdio.h>\nint main() { fprintf(stdout, \"Hello\\n\"); return 0; }\n";
    f.cc("gcc", "hello.c", src, &["-fpie", "-mcmodel=large"]);
    f.driver_link_ok("gcc", &["-pie", "hello.o", "-o", "hello"]);
    let run = f.exec("hello");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
    assert_eq!(stdout(&run), "Hello\n");
}

/// Gold PR 16900: an i386 shared library linked with `-Bsymbolic` and no
/// PLT entries left the reserved first word of `.got.plt` zero instead of
/// the address of `_DYNAMIC`, which NetBSD's `ld.elf_so` relies on. The
/// first `.got.plt` word must hold `_DYNAMIC`.
#[test]
fn pr_16900_got_plt_first_word_is_dynamic_without_plt() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "bla.c", "void h(void);\nvoid f(void) { h(); }\n", &["-m32", "-fpic"]);
    f.cc("gcc", "bla2.c", "void h(void) { }\n", &["-m32", "-fpic"]);
    f.gold_ok(&["-m", "elf_i386", "-Bshareable", "-e", "f", "-Bsymbolic", "-o", "gold.bin", "bla2.o", "bla.o"]);
    let dynamic = f.symbol("gold.bin", "_DYNAMIC").expect("_DYNAMIC");
    let got_plt = f.section_bytes("gold.bin", ".got.plt");
    let first = u32::from_le_bytes(got_plt[..4].try_into().unwrap());
    assert_eq!(u64::from(first), dynamic, ".got.plt[0] must be _DYNAMIC");
}

/// Gold PR 17081: gold did not define `__rel_iplt_start`/`__rel_iplt_end`
/// for static ARM links, so glibc's startup code could not apply the
/// IRELATIVE relocations and static programs with IFUNCs crashed. The
/// symbols must bracket the IRELATIVE relocation and a static IFUNC
/// program must run.
#[test]
fn pr_17081_arm_static_rel_iplt_symbols() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-gcc", "qemu-arm-static"]) else {
        return;
    };
    let src = r#"
 .syntax unified
 .arch armv7-a
 .globl _start
 .type _start,%function
_start:
 bl my_memcpy
 bl __rel_iplt_start
 .type resolver,%function
resolver:
 bx lr
 .globl my_memcpy
 .type my_memcpy, %gnu_indirect_function
 .set my_memcpy, resolver
 .data
 .word __rel_iplt_start, __rel_iplt_end
"#;
    f.gas("arm-linux-gnueabihf-as", "start", src, &[]);
    f.gold_ok(&["-Bstatic", "start.o", "-o", "t"]);
    let start = f.symbol("t", "__rel_iplt_start").expect("__rel_iplt_start");
    let end = f.symbol("t", "__rel_iplt_end").expect("__rel_iplt_end");
    assert_eq!(end - start, 8, "one Elf32_Rel between the bounds");
    let relocs = f.readelf(&["-r"], "t");
    let irelative = relocs.lines().filter(|line| line.contains("R_ARM_IRELATIVE")).count();
    assert_eq!(irelative, 1, "{relocs}");

    let ifunc = "static int impl(void) { return 42; }\nstatic void *resolve(void) { return (void *)impl; }\n\
                 int my_fn(void) __attribute__((ifunc(\"resolve\")));\n\
                 int main(void) { return my_fn() == 42 ? 0 : 1; }\n";
    f.cc("arm-linux-gnueabihf-gcc", "ifn.c", ifunc, &["-O2"]);
    f.driver_link_ok("arm-linux-gnueabihf-gcc", &["-static", "ifn.o", "-o", "ifn"]);
    let run = f.qemu("qemu-arm-static", "/usr/arm-linux-gnueabihf", "ifn");
    assert_eq!(run.status.code(), Some(0), "{run:?}");
}

/// Gold PR 17432: with `-flto -fprofile-generate`, the plugin's placeholder
/// for a TLS common symbol was not replaced by the real TLS definition,
/// and gold hit an internal error in `relocate_tls`. The link must succeed
/// and the program run.
#[test]
fn pr_17432_lto_profile_generate_tls() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc("g++", "main.cc", "int main () {}\n", &["-flto", "-fprofile-generate"]);
    f.driver_link_ok("g++", &["-flto", "-fprofile-generate", "main.o", "-o", "main"]);
    let run = f.exec("main");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
}
