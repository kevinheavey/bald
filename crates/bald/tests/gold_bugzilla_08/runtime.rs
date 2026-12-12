//! Programs that must run correctly: LTO with --gc-sections exceptions,
//! i386 TLS GD->IE, STT_COMMON definitions in shared libraries and i386
//! PIE GOTOFF copy relocations.

use super::*;
use bald_test_support_host_tools::skip_unless;

/// Gold PR 17639: with LTO and `--gc-sections`, gold laid out the
/// deferred `.eh_frame` sections before the LTO replacement objects, so
/// crtend's terminator came first; `.eh_frame` started with a zero
/// terminator and exceptions aborted. Exceptions must be caught and
/// `.eh_frame` must parse cleanly.
#[test]
fn pr_17639_lto_gc_sections_eh_frame() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.write("foo.cpp", "#include <stdio.h>\nvoid foo(int n) { puts(\"FOO\"); throw 42; }\n");
    f.write(
        "main.cpp",
        "#include <stdio.h>\nextern void foo(int x);\nint main(void) {\n  puts(\"calling foo\");\n\
         try { foo(1); } catch (int i) { printf(\"Caught %d\\n\", i); }\n  puts(\"done with foo\");\n\
         return 0;\n}\n",
    );
    let flags = ["-flto", "-ffat-lto-objects", "-O2", "-Wl,--gc-sections"];
    f.driver_link_ok("g++", &[&flags[..], &["foo.cpp", "main.cpp", "-o", "eh"]].concat());
    assert_eq!(stdout(&f.exec("eh")), "calling foo\nFOO\nCaught 42\ndone with foo\n");
    let frames = f.stdout("readelf", &["--debug-dump=frames", "eh"]);
    let first = frames.lines().find(|line| line.starts_with("0000")).expect("an .eh_frame entry");
    assert!(first.ends_with("CIE"), "first .eh_frame entry is not a CIE: {first}");
    assert!(!frames.contains("Invalid") && !frames.contains("Warning"), "{frames}");
}

/// Gold PR 18106: gold's i386 TLS GD->IE optimisation only handled the
/// SIB-form `leal x@tlsgd(,%ebx,1)`, rejecting the 5-byte non-SIB
/// `leal x@tlsgd(%ebx)` + `call ___tls_get_addr@PLT` + `nop` sequence with
/// "TLS relocation against invalid instruction". It must link and the
/// program must read the shared library's TLS variable.
#[test]
fn pr_18106_i386_gd_to_ie_non_sib_lea() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    skip_unless!(bald_test_support_base::i386::toolchain("gcc"));
    f.cc("gcc", "tlsmod.c", "__thread int x = 42;\n", &["-m32", "-fPIC"]);
    f.driver_link_ok("gcc", &["-m32", "-shared", "-o", "libtlsmod.so", "tlsmod.o"]);
    f.gas(
        "as",
        "getx",
        "\t.text\n\t.globl getx\n\t.type getx,@function\ngetx:\n\tpushl %ebx\n\tcall 1f\n1:\tpopl %ebx\n\
         \taddl $_GLOBAL_OFFSET_TABLE_+[.-1b], %ebx\n\tleal x@tlsgd(%ebx), %eax\n\
         \tcall ___tls_get_addr@PLT\n\tnop\n\tmovl (%eax), %eax\n\tpopl %ebx\n\tret\n\t.size getx,.-getx\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
        &["--32"],
    );
    f.cc(
        "gcc",
        "main.c",
        "#include <stdio.h>\nint getx(void);\nint main(void) { printf(\"%d\\n\", getx()); return 0; }\n",
        &["-m32", "-fno-pie"],
    );
    f.driver_link_ok("gcc", &["-m32", "-no-pie", "-o", "tst", "main.o", "getx.o", "-L.", "-ltlsmod"]);
    let out = f.exec("tst");
    assert_eq!(stdout(&out), "42\n", "{}", stderr(&out));
    // GD->IE rewrote the call: no __tls_get_addr call is left in getx.
    let dis = f.objdump(&["-d"], "tst");
    let getx = dis.split_once("<getx>:").unwrap().1.split("\n\n").next().unwrap();
    assert!(!getx.contains("tls_get_addr"), "{getx}");
}

/// Gold PR 18288 (and duplicate 18308): gold treated an STT_COMMON symbol
/// in a shared library (GCC's `__gnu_lto_v1` marker) as a common to
/// allocate, taking its address as the alignment, which gave `.bss` a
/// huge odd alignment. An STT_COMMON definition in a shared object is an
/// ordinary data definition: the program must read its value through a
/// copy (or GOT) reference.
#[test]
fn pr_18288_stt_common_in_shared_library_is_data() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    f.asm(
        "lib",
        "\t.data\n\t.p2align 4\n\t.zero 0x90\n\t.globl cvar\n\t.type cvar,@object\n\t.size cvar,4\n\
         cvar:\t.long 42\n",
    );
    f.ld_ok(&["-shared", "-o", "libcd.so", "lib.o"]);
    assert_eq!(f.set_symbol_type("libcd.so", "cvar", 5), 2, "cvar in .dynsym and .symtab");
    let dynsyms = f.readelf(&["--dyn-syms"], "libcd.so");
    assert!(dynsyms.lines().any(|l| l.contains(" COMMON ") && l.ends_with(" cvar")), "{dynsyms}");
    let source = "#include <stdio.h>\nextern int cvar;\nint main(void) { printf(\"%d\\n\", cvar); return 0; }\n";
    f.cc("gcc", "main.c", source, &["-O2", "-fno-pie"]);
    f.cc("gcc", "pie.c", source, &["-O2", "-fpie"]);
    for (mode, obj) in [("-no-pie", "main.o"), ("-pie", "pie.o")] {
        f.driver_link_ok("gcc", &[mode, "-o", "prog", obj, "-L.", "-lcd"]);
        let out = f.exec("prog");
        assert_eq!(stdout(&out), "42\n", "{mode}: {}", stderr(&out));
        let relocs = f.readelf(&["-r"], "prog");
        assert!(!relocs.lines().any(|l| l.contains("JUMP_SLOT") && l.contains("cvar")), "{mode}:\n{relocs}");
        let sections = f.readelf(&["-S"], "prog");
        let bss = sections.lines().find(|l| l.contains(" .bss ")).unwrap();
        let align: u64 = bss.split_whitespace().last().unwrap().parse().unwrap();
        assert!(align <= 64, "{mode}: odd .bss alignment: {bss}");
    }
}

/// Gold PR 18296: gold allowed copy relocations in PIE only for
/// PC-relative references, but i386 PIE code reads globals with
/// `sym@GOTOFF(%ebx)`; for a variable defined in a shared library gold
/// produced a broken program. The PIE must get a copy relocation and
/// print "PASS" twice.
#[test]
fn pr_18296_i386_pie_gotoff_to_shared_variable() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    skip_unless!(bald_test_support_base::i386::toolchain("gcc"));
    f.cc(
        "gcc",
        "bar.c",
        "#include <stdio.h>\nchar *bar = \"PASS\";\n\
         extern char *bar_alias __attribute__ ((weak, alias (\"bar\")));\n\
         void foo (char *x) { printf (\"%s\\n\", x); }\n",
        &["-m32", "-O2", "-fpic"],
    );
    f.driver_link_ok("gcc", &["-m32", "-shared", "-o", "libbar.so", "bar.o"]);
    f.gas(
        "as",
        "x",
        "\t.section .text.startup,\"ax\",@progbits\n\t.p2align 4,,15\n\t.globl main\n\t.type main, @function\n\
         main:\n\tleal 4(%esp), %ecx\n\tandl $-16, %esp\n\tpushl -4(%ecx)\n\tpushl %ebp\n\tmovl %esp, %ebp\n\
         \tpushl %ebx\n\tpushl %ecx\n\tcall __x86.get_pc_thunk.bx\n\taddl $_GLOBAL_OFFSET_TABLE_, %ebx\n\
         \tsubl $12, %esp\n\tpushl bar_alias@GOTOFF(%ebx)\n\tcall foo@PLT\n\tpopl %eax\n\
         \tmovl ptr@GOTOFF(%ebx), %eax\n\tpushl (%eax)\n\tcall foo@PLT\n\taddl $16, %esp\n\
         \tleal -8(%ebp), %esp\n\txorl %eax, %eax\n\tpopl %ecx\n\tpopl %ebx\n\tpopl %ebp\n\
         \tleal -4(%ecx), %esp\n\tret\n\t.size main, .-main\n\t.globl ptr\n\
         \t.section .data.rel.local,\"aw\",@progbits\n\t.align 4\n\t.type ptr, @object\n\t.size ptr, 4\n\
         ptr:\n\t.long bar_alias\n\
         \t.section .text.__x86.get_pc_thunk.bx,\"axG\",@progbits,__x86.get_pc_thunk.bx,comdat\n\
         \t.globl __x86.get_pc_thunk.bx\n\t.hidden __x86.get_pc_thunk.bx\n\t.type __x86.get_pc_thunk.bx, @function\n\
         __x86.get_pc_thunk.bx:\n\tmovl (%esp), %ebx\n\tret\n\t.section .note.GNU-stack,\"\",@progbits\n",
        &["--32"],
    );
    f.driver_link_ok("gcc", &["-m32", "-pie", "-o", "x", "x.o", "-L.", "-lbar"]);
    let out = f.exec("x");
    assert_eq!(stdout(&out), "PASS\nPASS\n", "{}", stderr(&out));
    let relocs = f.readelf(&["-r"], "x");
    assert!(relocs.lines().any(|l| l.contains("R_386_COPY") && l.contains("bar_alias")), "{relocs}");
}
