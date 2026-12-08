//! Garbage collection and identical code folding: GC roots, personality
//! routines, merge-section addends and unwind information.

use super::*;

/// Gold PR 22566: with `--gc-sections -shared`, gold made `foo` a GC root as
/// soon as it saw a default-visibility definition, although a later object
/// marks it hidden (the most constraining visibility wins), so `foo`'s 4 KiB
/// section survived when `t1.o` came first. In both orders the section must
/// be collected.
#[test]
fn pr_22566_hidden_from_later_object_is_not_gc_root() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("t1", ".globl foo\nfoo:\n.zero 4096\n");
    f.asm("t2", ".hidden foo\n.int foo-.\n");
    for (out, order) in [("a.so", ["t1.o", "t2.o"]), ("b.so", ["t2.o", "t1.o"])] {
        f.gold_ok(&["-shared", "--gc-sections", order[0], order[1], "-o", out]);
        let text = f.section(out, ".text").map_or(0, |(_, _, size)| size);
        assert!(text < 4096, "{out} ({order:?}) kept foo's section ({text:#x} bytes of .text)");
        assert_eq!(f.symbol(out, "foo"), None, "{out} kept foo:\n{}", f.readelf(&["-s"], out));
    }
}

/// Gold PR 22724: `--gc-sections` removed a personality routine that was
/// referenced only from a CIE (`.cfi_personality`), because gold kept only
/// sections whose name contains "personality"; unwinding through the
/// trampoline then crashed. The routine must be kept and run.
#[test]
fn pr_22724_gc_keeps_cfi_personality_routine() {
    let Some(f) = Fixture::native(&["g++", "as"]) else { return };
    f.asm(
        "tramp",
        "\t.text\n\t.globl call_it\ncall_it:\n\t.cfi_startproc\n\t.cfi_personality 0x1b,nop_pers\n\
         \tpushq %rbp\n\t.cfi_def_cfa_offset 16\n\t.cfi_offset 6, -16\n\tmovq %rsp, %rbp\n\
         \tcall do_unwind\n\tnop\n\tpopq %rbp\n\t.cfi_def_cfa 7, 8\n\tret\n\t.cfi_endproc\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    f.cc(
        "g++",
        "main.cc",
        r#"#include <cstdio>
#include <exception>
#include <unwind.h>
extern "C" void do_unwind(void) { throw new std::exception(); }
extern "C" __attribute__((visibility("hidden"))) _Unwind_Reason_Code
nop_pers(int, _Unwind_Action, _Unwind_Exception_Class, struct _Unwind_Exception *, struct _Unwind_Context *) {
  std::puts("running personality");
  return _URC_CONTINUE_UNWIND;
}
extern "C" void call_it(void);
int main() {
  try { call_it(); } catch (...) { std::puts("caught exception!"); return 0; }
  std::puts("failed");
  return 1;
}
"#,
        &["-O2", "-ffunction-sections"],
    );
    f.driver_link_ok("g++", &["tramp.o", "main.o", "-Wl,--gc-sections", "-o", "repro"]);
    let out = f.exec("repro");
    assert!(out.status.success(), "{:?}\n{}{}", out.status, stdout(&out), stderr(&out));
    assert_eq!(stdout(&out), "running personality\nrunning personality\ncaught exception!\n");
}

/// Gold PR 22820 (a duplicate of PR 20642): ICF folded two functions that
/// load `.LC0+6` and `.LC1+6` from a mergeable string section, because it
/// applied the addend before identifying the string and so compared only
/// the identical tails "SION". The functions must stay distinct.
#[test]
fn pr_22820_icf_keeps_functions_using_different_merge_strings() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    f.asm(
        "icf",
        "\t.section .rodata.str1.1,\"aMS\",@progbits,1\n.LC0:\t.string \"PS_VERSION\"\n.LC1:\t.string \"IS_VERSION\"\n\
         \t.section .text.f1,\"ax\",@progbits\n\t.globl f1\n\t.type f1,@function\nf1:\tleaq .LC0+6(%rip), %rax\n\tret\n\
         \t.section .text.f2,\"ax\",@progbits\n\t.globl f2\n\t.type f2,@function\nf2:\tleaq .LC1+6(%rip), %rax\n\tret\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    f.cc(
        "gcc",
        "main.c",
        "#include <stdio.h>\nconst char *f1(void);\nconst char *f2(void);\n\
         int main(void) { printf(\"%c%c\\n\", f1()[-6], f2()[-6]); return 0; }\n",
        &["-O2"],
    );
    for mode in ["safe", "all"] {
        let exe = format!("icf-{mode}");
        f.driver_link_ok("gcc", &[&format!("-Wl,--icf={mode}"), "main.o", "icf.o", "-o", &exe]);
        assert_ne!(f.symbol(&exe, "f1"), f.symbol(&exe, "f2"), "--icf={mode} folded f1 and f2");
        let out = f.exec(&exe);
        assert_eq!(stdout(&out), "PI\n", "--icf={mode}: {}", stderr(&out));
    }
}

/// Gold PR 23046: on ARM, `--icf=safe` crashed in `gc_process_relocs` on
/// `R_ARM_TARGET1` relocations (from `.init_array`/`.fini_array` entries,
/// for global and local functions) because no target was passed in. The
/// link must succeed and turn the entries into ABS32/RELATIVE relocations.
#[test]
fn pr_23046_arm_icf_safe_with_target1_relocations() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-as"]) else { return };
    f.gas(
        "arm-linux-gnueabihf-as",
        "dtor",
        "\t.syntax unified\n\t.arm\n\
         \t.section .text.ldtor,\"ax\",%progbits\n\t.type ldtor,%function\nldtor:\tmov r0, #1\n\tbx lr\n\
         \t.section .text.gdtor,\"ax\",%progbits\n\t.globl gdtor\n\t.type gdtor,%function\ngdtor:\tmov r0, #2\n\tbx lr\n\
         \t.section .text.gctor,\"ax\",%progbits\n\t.globl gctor\n\t.type gctor,%function\ngctor:\tmov r0, #3\n\tbx lr\n\
         \t.section .init_array,\"aw\",%init_array\n\t.p2align 2\n\t.word gctor(target1)\n\
         \t.section .fini_array,\"aw\",%fini_array\n\t.p2align 2\n\t.word ldtor(target1)\n\t.word gdtor(target1)\n",
        &[],
    );
    assert!(f.readelf(&["-r"], "dtor.o").contains("R_ARM_TARGET1"));
    for (out, extra) in [("icf.so", None), ("icf-gc.so", Some("--gc-sections"))] {
        let mut args = vec!["-m", "armelf_linux_eabi", "--icf=safe", "-shared", "dtor.o", "-o", out];
        args.extend(extra);
        f.gold_ok(&args);
        let relocs = f.readelf(&["-r"], out);
        assert!(relocs.contains("R_ARM_RELATIVE"), "{out}: no RELATIVE for ldtor:\n{relocs}");
        for name in ["gctor", "gdtor"] {
            assert!(
                relocs.lines().any(|line| line.contains("R_ARM_ABS32") && line.trim_end().ends_with(name)),
                "{out}: no ABS32 for {name}:\n{relocs}"
            );
        }
    }
}

/// Gold PR 23482 (a duplicate of PR 21066): ICF folded two `.cold`
/// fragments with identical code although their unwind information
/// differs (they run in different frames of their hot parts), so throwing
/// through the second one used the first one's CFI and crashed. Sections
/// whose FDEs differ must not be folded.
#[test]
#[ignore = "Bald shares gold PR 23482: --icf=all folds code sections whose .eh_frame CFI differs"]
fn pr_23482_icf_keeps_fragments_with_different_cfi() {
    let Some(f) = Fixture::native(&["g++", "as"]) else { return };
    f.asm(
        "cold",
        "\t.section .text.hot1,\"ax\",@progbits\n\t.globl hot1\n\t.type hot1,@function\nhot1:\n\t.cfi_startproc\n\
         \tpushq %rbx\n\t.cfi_def_cfa_offset 16\n\t.cfi_offset %rbx, -16\n\tjmp cold1\n\t.cfi_endproc\n\
         \t.section .text.unlikely.cold1,\"ax\",@progbits\n\t.type cold1,@function\ncold1:\n\t.cfi_startproc\n\
         \t.cfi_def_cfa_offset 16\n\t.cfi_offset %rbx, -16\n\tcall do_throw\n\tud2\n\t.cfi_endproc\n\
         \t.section .text.hot2,\"ax\",@progbits\n\t.globl hot2\n\t.type hot2,@function\nhot2:\n\t.cfi_startproc\n\
         \tpushq %rbx\n\t.cfi_def_cfa_offset 16\n\t.cfi_offset %rbx, -16\n\tpushq %rbp\n\t.cfi_def_cfa_offset 24\n\
         \t.cfi_offset %rbp, -24\n\tsubq $8, %rsp\n\t.cfi_def_cfa_offset 32\n\tjmp cold2\n\t.cfi_endproc\n\
         \t.section .text.unlikely.cold2,\"ax\",@progbits\n\t.type cold2,@function\ncold2:\n\t.cfi_startproc\n\
         \t.cfi_def_cfa_offset 32\n\t.cfi_offset %rbx, -16\n\t.cfi_offset %rbp, -24\n\tcall do_throw\n\tud2\n\
         \t.cfi_endproc\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    f.cc(
        "g++",
        "main.cc",
        r#"#include <cstdio>
extern "C" void hot1(void);
extern "C" void hot2(void);
extern "C" void do_throw(void) { throw 7; }
int main() {
  try { hot1(); std::puts("no throw 1"); } catch (int v) { std::printf("caught 1: %d\n", v); }
  try { hot2(); std::puts("no throw 2"); } catch (int v) { std::printf("caught 2: %d\n", v); }
  return 0;
}
"#,
        &["-O2"],
    );
    for mode in ["safe", "all"] {
        let exe = format!("t-{mode}");
        f.driver_link_ok("g++", &[&format!("-Wl,--icf={mode}"), "main.o", "cold.o", "-o", &exe]);
        let out = f.exec(&exe);
        assert!(out.status.success(), "--icf={mode}: {:?}\n{}{}", out.status, stdout(&out), stderr(&out));
        assert_eq!(stdout(&out), "caught 1: 7\ncaught 2: 7\n", "--icf={mode}");
    }
}
