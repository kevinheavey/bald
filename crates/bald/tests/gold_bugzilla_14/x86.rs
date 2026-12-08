//! x86-64 (and i386) symbol resolution, relocation and output checks.

use super::*;

/// Gold PR 23856: in non-PIC executables, absolute references to an
/// undefined weak function were given the address of a PLT slot, so
/// `if (&f) f();` called through a PLT entry that could not be resolved
/// (seen with musl). Undefined weak symbols referenced from non-PIC code in
/// a non-PIE executable must resolve to 0.
#[test]
fn pr_23856_undefined_weak_is_zero_in_non_pic_executable() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let source = "#include <stdio.h>\n\
        extern void maybe(void) __attribute__((weak));\n\
        extern int maybe_data __attribute__((weak));\n\
        int main(void) {\n\
          void (*p)(void) = maybe;\n\
          if (p) { p(); return 1; }\n\
          if (&maybe_data) return 2;\n\
          puts(\"ok\");\n\
          return 0;\n\
        }\n";
    f.cc("gcc", "w.c", source, &["-fno-pic", "-O0"]);
    f.driver_link_ok("gcc", &["-no-pie", "w.o", "-o", "w"]);
    let out = f.exec("w");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "ok\n");

    // The i386 flavour the musl report was about.
    if f.command("gcc").args(["-m32", "-fno-pic", "-c", "w.c", "-o", "w32.o"]).status().is_ok_and(|s| s.success())
        && f.driver_link("gcc", &["-m32", "-no-pie", "w32.o", "-o", "w32"]).status.success()
    {
        let out = f.exec("w32");
        assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    } else {
        eprintln!("skipping the i386 half: no working gcc -m32");
    }
}

/// Gold PR 23880: relocations in `.gnu.build.attributes` notes against a
/// code section removed by `--gc-sections` were reported as errors
/// ("relocation refers to local symbol ... defined in a discarded section").
/// Non-allocated notes referencing collected sections must not fail the
/// link.
#[test]
fn pr_23880_build_attribute_notes_survive_gc_of_their_code() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm(
        "ba",
        ".text\n.globl _start\n_start:\n  mov $60, %eax\n  xor %edi, %edi\n  syscall\n\
         .section .text.unused,\"ax\",@progbits\nunused:\n  ret\n\
         .section .gnu.build.attributes,\"\",@note\n  .balign 4\n  .long 8\n  .long 16\n  .long 0x100\n\
         .asciz \"GA$\\x013a1\"\n  .balign 4\n  .quad .text.unused\n  .quad .text.unused + 1\n",
    );
    f.gold_ok(&["--gc-sections", "ba.o", "-o", "ba"]);
    assert!(f.section("ba", ".gnu.build.attributes").is_some());
    assert!(f.section("ba", ".text.unused").is_none(), "the unused code must still be collected");
    if x86_64_linux() {
        assert_eq!(f.exec("ba").status.code(), Some(0));
    }
}

/// Gold PR 24286: a call to an undefined symbol declared with protected
/// visibility, defined only through `--defsym blah=foo`, hit an internal
/// error in the x86-64 `R_X86_64_PLT32` relocation when building a shared
/// library. The library must link and the call must reach `foo`.
#[test]
fn pr_24286_protected_reference_to_defsym_definition() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "foo.c", "int foo(void)\n{\n        return 42;\n}\n", &["-fPIC"]);
    f.cc(
        "gcc",
        "uses-blah.c",
        "extern int blah(void) __attribute__((visibility(\"protected\")));\n\
         int bar(void)\n{\n        return blah();\n}\n",
        &["-fPIC"],
    );
    f.driver_link_ok("gcc", &["-shared", "-o", "libblah.so", "uses-blah.o", "foo.o", "-Wl,--defsym,blah=foo"]);
    f.cc("gcc", "m.c", "int bar(void);\nint main(void) { return bar(); }\n", &[]);
    f.run_ok("gcc", &["-o", "m", "m.o", "-L.", "-lblah"]);
    assert_eq!(f.exec("m").status.code(), Some(42));
}

/// Gold PR 25034: with 3 GiB of arrays in `.bss` before `x`, gold relaxed
/// `movq x@GOTPCREL(%rip)` to `lea x(%rip)` although `x` was more than 2 GiB
/// away, wrapping the displacement so the store through it segfaulted.
/// GOTPCRELX may only be relaxed when the target is in range.
#[test]
fn pr_25034_gotpcrelx_not_relaxed_out_of_range() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let source = "struct { double a[512][512][512]; double b[512][512][512]; double c[512][512][512]; } bigarrays;\n\
        int x;\n\
        int main(void) {\n\
          bigarrays.a[1][1][1] = 1.0;\n\
          bigarrays.c[511][511][511] = 2.0;\n\
          x = 20;\n\
          return x == 20 && bigarrays.c[511][511][511] == 2.0 ? 0 : 1;\n\
        }\n";
    f.cc("gcc", "big.c", source, &["-O0", "-fPIC"]);
    for mode in ["-no-pie", "-pie"] {
        f.driver_link_ok("gcc", &[mode, "big.o", "-o", "big"]);
        let x = f.symbol("big", "x").expect("x");
        let arrays = f.symbol("big", "bigarrays").expect("bigarrays");
        assert!(x.abs_diff(arrays) < (1 << 33), "layout is unexpected: x {x:#x}, arrays {arrays:#x}");
        let out = f.exec("big");
        assert_eq!(out.status.code(), Some(0), "{mode}: {:?} {}", out.status, stderr(&out));
    }
}

/// Gold PR 25236: a common symbol in a relocatable object (size 1) that is
/// also a larger common-like definition in a shared library (size 8) was
/// output with size 1; GNU ld takes the largest size, since at run time the
/// library may bind to this definition. The exported symbol must have size
/// 8 (and the version-script version).
#[test]
fn pr_25236_common_takes_size_from_shared_library() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm("a", " .globl mpi_fortran_argvs_null_\n .comm mpi_fortran_argvs_null_,1,16\n");
    f.asm("b", " .globl mpi_fortran_argvs_null_\n .comm mpi_fortran_argvs_null_,8,16\n");
    f.ld_ok(&["-shared", "b.o", "-o", "libb.so"]);
    f.write("v.map", "OMPI_2.0.0 {global: mpi_fortran_argvs_null_;};");
    f.gold_ok(&["-shared", "a.o", "libb.so", "--version-script", "v.map", "-o", "a.so"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "a.so");
    let line = dynsyms.lines().find(|l| l.contains("mpi_fortran_argvs_null_")).unwrap_or_else(|| panic!("{dynsyms}"));
    let fields: Vec<&str> = line.split_whitespace().collect();
    assert_eq!(fields[2], "8", "{line}");
    assert_ne!(fields[6], "UND", "{line}");
    assert!(fields[7].ends_with("@@OMPI_2.0.0"), "{line}");
}

const GDESC_AND_IE: &str = "\t.text\n\
\t.globl\tvia_desc\n\t.type\tvia_desc, @function\nvia_desc:\n\
\tsubq\t$8, %rsp\n\tleaq\tfoo@TLSDESC(%rip), %rax\n\tcall\t*foo@TLSCALL(%rax)\n\
\taddq\t%fs:0, %rax\n\taddq\t$8, %rsp\n\tret\n\
\t.globl\tvia_ie\n\t.type\tvia_ie, @function\nvia_ie:\n\
\tmovq\t%fs:0, %rax\n\taddq\tfoo@gottpoff(%rip), %rax\n\tret\n\
\t.section\t.tdata,\"awT\",@progbits\n\t.align 4\n\t.type\tfoo, @object\n\t.size\tfoo, 4\nfoo:\n\t.long\t30\n\
\t.section\t.note.GNU-stack,\"\",@progbits\n";

/// Gold PR 25476: in a shared library with both TLSDESC (GDesc) and IE
/// accesses to the same variable, gold kept the descriptor sequence while
/// GNU ld rewrote it to the IE form. Whatever the linker does, both access
/// sequences must yield the same, correct address at run time.
#[test]
fn pr_25476_gdesc_and_ie_accesses_agree() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.asm("gdie", GDESC_AND_IE);
    f.gold_ok(&["-shared", "gdie.o", "-o", "libgdie.so"]);
    f.cc(
        "gcc",
        "m.c",
        "int *via_desc(void); int *via_ie(void);\n\
         int main(void) { int *a = via_desc(), *b = via_ie(); return (a == b && *a == 30) ? 0 : 1; }\n",
        &[],
    );
    f.run_ok("gcc", &["-o", "m", "m.o", "-L.", "-lgdie"]);
    assert_eq!(f.exec("m").status.code(), Some(0));
}

/// Gold PR 25476: when a shared library also has an IE GOT slot for a TLS
/// variable, GNU ld relaxes `lea foo@TLSDESC(%rip); call *foo@TLSCALL` to a
/// load from that slot and a nop, so no TLSDESC descriptor (and no
/// `R_X86_64_TLSDESC` relocation) is needed. Gold never relaxed GDesc in a
/// shared link.
#[test]
#[ignore = "Bald follows LLD here (gold PR 25476): keeps the TLSDESC descriptor instead of relaxing GDesc to the existing IE slot"]
fn pr_25476_gdesc_relaxes_to_existing_ie_slot_in_shared_library() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm("gdie", GDESC_AND_IE);
    f.gold_ok(&["-shared", "gdie.o", "-o", "libgdie.so"]);
    let relocs = f.readelf(&["-r"], "libgdie.so");
    assert!(!relocs.contains("R_X86_64_TLSDESC"), "{relocs}");
    assert_eq!(relocs.matches("R_X86_64_TPOFF64").count(), 1, "{relocs}");
    let text = f.objdump(&["-d", "--no-show-raw-insn"], "libgdie.so");
    let body: String = text.split("<via_desc>:").nth(1).unwrap().lines().take(4).collect::<Vec<_>>().join("\n");
    assert!(body.contains("mov ") && !body.contains("call"), "{body}");
}

/// Gold PR 25636: a C++ virtual function defined in a shared library and
/// referenced only from its vtable (an absolute data relocation) got a PLT
/// entry and a `JUMP_SLOT` relocation. GNU ld emits just the data
/// relocation; a function that is never called needs no PLT entry.
#[test]
fn pr_25636_vtable_only_function_gets_no_plt_entry() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let source = "class Test {\n   virtual void f();\n};\n\nvoid Test::f() {}\n";
    let mut modes = vec!["-m64"];
    if f.command("g++")
        .args(["-m32", "-fPIC", "-c", "-x", "c++", "/dev/null", "-o", "probe.o"])
        .status()
        .is_ok_and(|s| s.success())
    {
        modes.push("-m32");
    }
    for mode in modes {
        let obj = format!("test{mode}.o");
        f.write("test.cpp", source);
        f.run_ok("g++", &[mode, "-fPIC", "-c", "test.cpp", "-o", obj.as_str()]);
        let lib = format!("libTest{mode}.so");
        f.driver_link_ok("g++", &[mode, "-shared", "-fPIC", "-o", lib.as_str(), obj.as_str()]);
        let relocs = f.readelf(&["-r"], &lib);
        assert!(relocs.contains("_ZN4Test1fEv"), "{mode}: the vtable relocation is missing:\n{relocs}");
        assert!(
            !relocs.lines().any(|l| l.contains("JUMP_SLOT") && l.contains("_ZN4Test1fEv")),
            "{mode}: unnecessary PLT entry:\n{relocs}"
        );
    }
}

/// Gold PR 25754: `movq bar@GOTPCREL(%rip)` against an absolute symbol
/// (`bar = 0x10000`) in a PIE was relaxed to `lea bar(%rip)`, which yields
/// `bar` plus the load bias instead of 0x10000. The loaded value must be the
/// absolute value.
#[test]
fn pr_25754_gotpcrelx_against_absolute_symbol_in_pie() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.asm(
        "abs",
        "  .text\n  .globl get\n  .type get,@function\nget:\n  movq bar@GOTPCREL(%rip), %rax\n  ret\n\
         \x20 .globl bar\n  bar = 0x10000\n  .section .note.GNU-stack,\"\",@progbits\n",
    );
    f.cc("gcc", "m.c", "long get(void);\nint main(void) { return get() == 0x10000 ? 0 : 1; }\n", &["-fPIE"]);
    f.driver_link_ok("gcc", &["-pie", "m.o", "abs.o", "-o", "m"]);
    assert_eq!(f.exec("m").status.code(), Some(0));
}

/// Gold PR 25872: with IBT-enabled inputs (`-fcf-protection`) gold used the
/// IBT PLT layout but computed the address of a local IFUNC's PLT entry
/// assuming a regular PLT slot, giving "relocation overflow" errors for
/// gold's ifuncmain7 test. Local IFUNCs called directly and through
/// pointers must work with the IBT PLT.
#[test]
fn pr_25872_local_ifunc_with_ibt_plt() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let source = "#include <stdlib.h>\n\
        extern int foo (void);\n\
        static int one (void) { return -30; }\n\
        static void * __attribute__ ((used)) foo_ifunc (void) __asm__ (\"foo\");\n\
        __asm__(\".type foo, %gnu_indirect_function\");\n\
        static void * __attribute__ ((used)) foo_ifunc (void) { return one; }\n\
        typedef int (*foo_p) (void);\n\
        foo_p foo_ptr = foo;\n\
        __attribute__ ((noinline)) foo_p get_foo_p (void) { return foo_ptr; }\n\
        __attribute__ ((noinline)) foo_p get_foo (void) { return foo; }\n\
        int main (void) {\n\
          foo_p p = get_foo ();\n\
          if (p != foo || p () != -30) abort ();\n\
          p = get_foo_p ();\n\
          if (p != foo || p () != -30) abort ();\n\
          if (foo_ptr != foo || foo_ptr () != -30 || foo () != -30) abort ();\n\
          return 0;\n\
        }\n";
    for (mode, pic) in [("-no-pie", "-fno-pic"), ("-pie", "-fPIE")] {
        f.cc("gcc", "ifuncmain7.c", source, &["-O2", "-fcf-protection", pic]);
        f.driver_link_ok("gcc", &[mode, "ifuncmain7.o", "-o", "ifuncmain7"]);
        let out = f.exec("ifuncmain7");
        assert_eq!(out.status.code(), Some(0), "{mode}: {:?} {}", out.status, stderr(&out));
    }
}

/// Gold PR 24853: STT_GNU_IFUNC and STB_GNU_UNIQUE lie in the OS-specific
/// ranges, so an output containing such symbols must say ELFOSABI_GNU in
/// its header; gold left ELFOSABI_NONE (here: inputs marked NONE).
#[test]
#[ignore = "Bald follows LLD here (gold PR 24853): keeps ELFOSABI_NONE when outputting IFUNC/UNIQUE symbols from NONE-marked inputs"]
fn pr_24853_ifunc_and_unique_output_sets_osabi_gnu() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm(
        "if",
        ".text\n.type impl,@function\nimpl: mov $42, %eax\n  ret\n\
         .globl sel\n.type sel,@gnu_indirect_function\nsel: lea impl(%rip), %rax\n  ret\n\
         .globl uniq\n.type uniq,@gnu_unique_object\n.data\nuniq: .long 1\n",
    );
    // Mark the input ELFOSABI_NONE, as other producers do.
    let mut bytes = std::fs::read(f.path("if.o")).unwrap();
    bytes[7] = 0;
    std::fs::write(f.path("if0.o"), &bytes).unwrap();
    f.gold_ok(&["-shared", "if0.o", "-o", "if.so"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "if.so");
    assert!(dynsyms.contains(" sel") && dynsyms.contains(" uniq"), "{dynsyms}");
    assert_eq!(std::fs::read(f.path("if.so")).unwrap()[7], 3, "EI_OSABI must be ELFOSABI_GNU");
}

/// Gold PR 24250: with `--gdb-index`, gold placed `.gdb_index` in the
/// section header table before sections at lower file offsets, so offsets
/// were not monotonically increasing, which tools such as dwz expect.
#[test]
fn pr_24250_section_offsets_increase_with_gdb_index() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let source = "static int helper(int x) { return x * 3; }\n\
        __attribute__((noinline)) int twice(int x) { return helper(x) + x; }\n\
        int main(void) { return twice(0); }\n";
    f.cc("gcc", "hello.c", source, &["-g", "-O2", "-ffunction-sections"]);
    f.driver_link_ok("gcc", &["-g", "hello.o", "-Wl,--gdb-index", "-o", "hello"]);
    assert!(f.section("hello", ".gdb_index").is_some(), "no .gdb_index");
    let sections = f.readelf(&["-S"], "hello");
    let mut last = 0;
    for line in sections.lines().filter(|l| l.trim_start().starts_with('[') && !l.contains("[Nr]")) {
        let rest = line.split_once(']').unwrap().1;
        let fields: Vec<&str> = rest.split_whitespace().collect();
        if fields.len() < 5 || fields[1] == "NULL" || fields[1] == "NOBITS" {
            continue;
        }
        let offset = u64::from_str_radix(fields[3], 16).unwrap();
        assert!(offset >= last, "offset of {} goes backwards:\n{sections}", fields[0]);
        last = offset;
    }
}

/// Gold PR 24526: `--gc-sections` must keep SHF_LINK_ORDER metadata
/// sections whose linked-to section is kept (and may drop those whose
/// linked-to section is collected); gold dropped `.bar` and `.zed` although
/// `.foo` was live. This is the GNU ld (PR ld/25490) and lld behaviour.
#[test]
fn pr_24526_link_order_sections_follow_their_target_under_gc() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm(
        "a",
        ".globl _start\n_start:\n.quad .foo\n\
         .section .foo,\"a\"\n.quad 0\n\
         .section .bar,\"ao\",@progbits,.foo\n.quad 0\n\
         .section .zed,\"ao\",@progbits,.foo\n.quad 0\n\
         .section .dead,\"a\"\n.quad 0\n\
         .section .deadmeta,\"ao\",@progbits,.dead\n.quad 0\n",
    );
    f.gold_ok(&["--gc-sections", "a.o", "-o", "a"]);
    for live in [".foo", ".bar", ".zed"] {
        assert!(f.section("a", live).is_some(), "{live} must be kept");
    }
    for dead in [".dead", ".deadmeta"] {
        assert!(f.section("a", dead).is_none(), "{dead} must be collected");
    }
}

/// Gold PR 23769: `ld.gold -r nosplit.o split.o` reported the files the
/// wrong way round ("cannot mix split-stack 'nosplit.o' and non-split-stack
/// 'split.o'"). GNU ld accepts the mix; if a linker rejects it, the
/// diagnostic must call `split.o` the split-stack one.
#[test]
fn pr_23769_split_stack_mix_in_relocatable_link() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "nosplit.c", "int nosplit(void) { return 1; }\n", &["-fno-split-stack"]);
    f.cc("gcc", "split.c", "int split(void) { return 2; }\n", &["-fsplit-stack"]);
    for (first, second) in [("nosplit.o", "split.o"), ("split.o", "nosplit.o")] {
        let out = f.gold(&["-r", first, second, "-o", "r.o"]);
        let text = no_crash(&out, "split-stack mix");
        if !out.status.success() {
            assert!(!text.contains("split-stack 'nosplit.o'"), "{text}");
            assert!(!text.contains("non-split-stack 'split.o'"), "{text}");
        }
    }
}
