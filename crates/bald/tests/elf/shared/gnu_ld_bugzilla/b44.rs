//! Batch b44: GNU ld PRs 34003-34227.

use super::*;

/// The value of the symbol `name` in `readelf -sW` output.
fn b44_symbol(image: &Path, name: &str) -> u64 {
    let symbols = readelf_stdout(&["-sW"], image);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().last() == Some(name))
        .unwrap_or_else(|| panic!("no symbol {name}:\n{symbols}"));
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
}

/// The address of section `name` in `readelf -SW` output.
fn b44_section_addr(image: &Path, name: &str) -> u64 {
    let sections = readelf_stdout(&["-SW"], image);
    let line = sections
        .lines()
        .find(|line| line.split_whitespace().any(|word| word == name))
        .unwrap_or_else(|| panic!("no section {name}:\n{sections}"));
    let fields: Vec<&str> = line.split(name).nth(1).unwrap().split_whitespace().collect();
    u64::from_str_radix(fields[1], 16).unwrap()
}

/// `riscv64-linux-gnu-objdump -d` of `image` (host objdump cannot
/// disassemble RISC-V).
fn b44_riscv_disassembly(image: &Path) -> String {
    tool_stdout("riscv64-linux-gnu-objdump", &["-d"], image)
}

/// PR ld/34088: an archive named by a linker-script `GROUP` (glibc's
/// `libm.a`) was appended after `crtn.o` when an LTO rescan extracted a
/// member, so its `.eh_frame` landed after the terminator and the static
/// program crashed registering frames. Checks that a static LTO program
/// using a builtin (`feclearexcept`) from such a group runs.
#[test]
fn pr_34088_lto_rescan_member_from_script_group_keeps_input_order() {
    if !elf_x86_64_host() || !glibc_static_available() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let member = cc(&t, "gcc", &["-O1"], "fe.c", "int feclearexcept(int e) { return e & 0; }\n");
    let real = t.path("libfereal.a");
    checked(Command::new("ar").arg("rcs").arg(&real).arg(&member));
    std::fs::write(t.path("libfe.a"), format!("GROUP ( {} )\n", real.display())).unwrap();
    std::fs::write(
        t.path("main.c"),
        "#include <stdio.h>\n#include <fenv.h>\nint main(void) {\n  feclearexcept(FE_ALL_EXCEPT);\n  \
         printf(\"PASS\\n\");\n  return 0;\n}\n",
    )
    .unwrap();
    let exe = t.path("pr34088");
    let out = driver(&t, "gcc")
        .args(["-static", "-flto", "-O0", "main.c", "-L."])
        .args(["-lfe", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let ran = run(&exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "PASS\n", "{:?}", ran.status);
}

/// PR ld/34102: `__exidx_start` could end up below `.ARM.exidx` when
/// `.ARM.extab` had an odd size, breaking the unwinder's table search.
/// Checks that the bounds match `.ARM.exidx` after a 2-byte `.ARM.extab`.
#[test]
fn pr_34102_exidx_start_is_the_exidx_section_after_odd_extab() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "a.s",
        "\t.syntax unified\n\t.text\n\t.globl _start\n\t.type _start,%function\n_start:\n\t.fnstart\n\
         \tldr r0, =__exidx_start\n\tldr r1, =__exidx_end\n\tbx lr\n\t.fnend\n\
         \t.globl __aeabi_unwind_cpp_pr0\n__aeabi_unwind_cpp_pr0:\n\tbx lr\n\
         \t.section .ARM.extab,\"a\",%progbits\n\t.byte 1, 2\n",
    );
    let exe = t.path("exe");
    let out = ld(&[], &[&object], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let exidx = b44_section_addr(&exe, ".ARM.exidx");
    assert_eq!(b44_symbol(&exe, "__exidx_start"), exidx);
    assert_eq!(exidx % 4, 0);
    assert_eq!(b44_symbol(&exe, "__exidx_end"), exidx + 16);
}

/// PR ld/34135: RISC-V GP relaxation of a `lui`/`lw`/`lw` group deleted the
/// shared `lui` when the first access fit the GP window but the second
/// (`%lo(g0+4)`) did not, leaving it to use a stale register. Checks, with
/// `g0` near the top of the GP window, that the program loads both words.
#[test]
fn pr_34135_gp_relaxation_keeps_the_hi20_anchor_of_unrelaxed_siblings() {
    if !have(&["riscv64-linux-gnu-as", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv64gc"],
        "c.s",
        "\t.text\n\t.globl _start\n_start:\n\t.option push\n\t.option norelax\n\tla gp, __global_pointer$\n\
         \t.option pop\n\tlui a2, %hi(g0)\n\tlw a3, %lo(g0)(a2)\n\tlw a4, %lo(g0+4)(a2)\n\tli a5, 10\n\
         \tmul a0, a3, a5\n\tadd a0, a0, a4\n\tli a7, 93\n\tecall\n\
         \t.section .sdata.g0,\"aw\"\n\t.globl g0\n\t.p2align 2\ng0:\t.word 1, 2\n",
    );
    for gp in [0x1000_17fc_u64, 0x1000_1800, 0x1000_1804, 0x1000_1808] {
        let script = t.path("l.ld");
        std::fs::write(
            &script,
            format!(
                "SECTIONS {{\n  . = 0x10000000;\n  .text : {{ *(.text*) }}\n  . = 0x10001ffc;\n  \
                 .sdata : {{ *(.sdata*) }}\n  __global_pointer$ = {gp:#x};\n}}\n"
            ),
        )
        .unwrap();
        let exe = t.path(&format!("gp-{gp:x}"));
        let out = ld(&["-m", "elf64lriscv", "--relax", "-T", script.to_str().unwrap()], &[&object], &exe);
        assert!(out.status.success(), "gp {gp:#x}: {}", String::from_utf8_lossy(&out.stderr));
        let ran = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert_eq!(ran.status.code(), Some(12), "gp {gp:#x}:\n{}", b44_riscv_disassembly(&exe));
    }
}

/// PR ld/34150: `--print-gc-sections` with `--fatal-warnings` turned the
/// informational "removing unused section" lines into a failed link.
/// Checks that the link succeeds and still reports the removed section.
#[test]
fn pr_34150_print_gc_sections_is_not_a_fatal_warning() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "a.s",
        ".section .text._start,\"ax\"\n.globl _start\n_start: ret\n.section .text.unused,\"ax\"\nunused: ret\n",
    );
    let out = ld(&["--gc-sections", "--print-gc-sections", "--fatal-warnings"], &[&object], &t.path("exe"));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    assert!(stderr.contains(".text.unused"), "{stderr}");
}

/// PR ld/34165: a hidden weak undefined thread-local (`x`, `x_used`)
/// tripped assertions and then segfaulted in the Alpha and AArch64 backends.
/// Checks that the upstream program links on every cross target at hand.
#[test]
fn pr_34165_hidden_weak_undefined_tls_links() {
    const SOURCE: &str = "extern __thread int x __attribute__((visibility(\"hidden\"))) __attribute__((weak));\n\
                          extern __thread int x_used __attribute__((visibility(\"hidden\"))) \
                          __attribute__((weak));\n\
                          int main(void) {\n  if (!x_used)\n    x++;\n  return 0;\n}\n";
    for compiler in [
        "gcc",
        "aarch64-linux-gnu-gcc",
        "arm-linux-gnueabihf-gcc",
        "riscv64-linux-gnu-gcc",
        "powerpc64le-linux-gnu-gcc",
        "powerpc64-linux-gnu-gcc",
        "powerpc-linux-gnu-gcc",
        "s390x-linux-gnu-gcc",
        "sparc64-linux-gnu-gcc",
        "m68k-linux-gnu-gcc",
        "sh4-linux-gnu-gcc",
    ] {
        if (compiler == "gcc" && !elf_x86_64_host()) || !have(&[compiler]) {
            continue;
        }
        let t = TestDir::new();
        std::fs::write(t.path("pr34165.c"), SOURCE).unwrap();
        for flags in [&[][..], &["-no-pie"]] {
            let out = driver(&t, compiler).args(["-O2", "pr34165.c", "-o", "pr34165"]).args(flags).output().unwrap();
            assert!(out.status.success(), "{compiler} {flags:?}: {}", String::from_utf8_lossy(&out.stderr));
        }
    }
}

/// PR ld/34180 (and its repost 34223): `--relax --emit-relocs` wrote GNU
/// ld's internal relaxation relocations (`R_RISCV_RVC_LUI`,
/// `R_RISCV_GPREL_I`, types 43/44) into the output. Checks that emitted
/// relocations use only standard types, for a scripted RV32IC image and a
/// default-layout RV64 one with a GP-reachable load.
#[test]
fn pr_34180_emit_relocs_does_not_leak_internal_relax_relocations() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let rv32 = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv32ic", "-mabi=ilp32"],
        "c32.s",
        "\t.option nopic\n\t.text\n\t.align 1\n\t.globl _start\n\t.type _start, @function\n_start:\n\
         \tlui a0, %hi(foo)\n\taddi a0, a0, %lo(foo)\n\t.skip 0x7f8\nfoo:\n\tret\n\t.size _start, .-_start\n",
    );
    let script = t.path("layout.ld");
    std::fs::write(&script, "ENTRY(_start)\nSECTIONS {\n  .text 0x00000000 : {\n    *(.text*)\n  }\n}\n").unwrap();
    let rv64 = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv64imac"],
        "c64.s",
        ".text\n.globl _start\n_start:\n lui a0, %hi(foo)\n addi a0, a0, %lo(foo)\n lui a1, %hi(bar)\n\
         \x20lw a1, %lo(bar)(a1)\nfoo: ret\n.section .sdata,\"aw\"\nbar: .word 5\n",
    );
    for (object, args) in [
        (&rv32, vec!["-m", "elf32lriscv", "--relax", "--emit-relocs", "-T", script.to_str().unwrap()]),
        (&rv64, vec!["-m", "elf64lriscv", "--relax", "--emit-relocs"]),
    ] {
        let exe = t.path("exe");
        let out = ld(&args, &[object], &exe);
        assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
        let relocs = readelf_stdout(&["-rW"], &exe);
        for internal in ["unrecognized", "RVC_LUI", "GPREL"] {
            assert!(!relocs.contains(internal), "{args:?}: {internal}\n{relocs}");
        }
    }
}

/// PR ld/34181 (and its repost 34224): after 256 nearby calls were relaxed,
/// a final `call baz` whose displacement ends up exactly one past `jal`'s
/// positive limit was still relaxed to `jal`, so the link failed with a
/// false "relocation truncated to fit". Checks the link succeeds and `foo`
/// still reaches `baz`, with `baz` pinned by output-section address and by
/// an in-section `. =` assignment.
#[test]
fn pr_34181_call_at_positive_jal_limit_after_relaxation() {
    if !have(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv64i"],
        "c.s",
        "\t.section .text.a, \"ax\"\n\t.align 2\n\t.globl _start\n_start:\n\t.rept 0x100\n\tcall bar\n\t.endr\n\
         \t.globl foo\nfoo:\n\tcall baz\n\t.section .text.b, \"ax\"\n\t.align 2\n\t.globl bar\nbar:\n\tnop\n\
         \t.section .text.c, \"ax\"\n\t.align 2\n\t.globl baz\nbaz:\n\tnop\n",
    );
    for (name, script) in [
        (
            "sections",
            "SECTIONS {\n\t.text.a 0x0 : { *(.text.a) }\n\t.text.b : { *(.text.b) }\n\
             \t.text.c 0x100400 : { *(.text.c) }\n}\n",
        ),
        ("dot", "SECTIONS {\n .text 0x10000 : { *(.text.a) *(.text.b) . = 0x110400; *(.text.c) }\n}\n"),
    ] {
        let script_path = t.path(&format!("{name}.ld"));
        std::fs::write(&script_path, script).unwrap();
        let exe = t.path(name);
        let out = ld(&["-m", "elf64lriscv", "--relax", "-T", script_path.to_str().unwrap()], &[&object], &exe);
        assert!(out.status.success(), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        let disassembly = b44_riscv_disassembly(&exe);
        let foo: String = disassembly.split("<foo>:").nth(1).unwrap().lines().take(3).collect();
        assert!(foo.contains("<baz>"), "{name}: foo does not reach baz:\n{foo}");
    }
}

/// PR ld/34225: a RISC-V PIE turned the GOT slot of an absolute symbol
/// (`.set symbol_abs, 42`, loaded with `lga`) into an `R_RISCV_RELATIVE`
/// relocation, so the loader would add the load base to a constant.
/// Checks there is no relative relocation and the slot holds 42.
#[test]
fn pr_34225_pie_got_slot_of_absolute_symbol_is_not_relative() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "a.s",
        ".text\n.global _start\n_start:\nlga x1, symbol_abs\n.global symbol_abs\n.set symbol_abs, 42\n",
    );
    let script = t.path("abs.ld");
    let layout = "ENTRY(_start)\nSECTIONS {\n\t.text 0x10000 : { *(.text*)}\n\t.got 0x20000 : { *(.got*) }\n}\n";
    std::fs::write(&script, layout).unwrap();
    let scripted = ["-m", "elf64lriscv", "-pie", "-T", script.to_str().unwrap()];
    for args in [&scripted[..3], &scripted[..]] {
        let exe = t.path("pie");
        let out = ld(args, &[&object], &exe);
        assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
        let relocs = readelf_stdout(&["-rW"], &exe);
        assert!(!relocs.contains("R_RISCV_RELATIVE"), "{args:?}:\n{relocs}");
        let got = readelf_stdout(&["-x", ".got"], &exe);
        assert!(got.contains("2a000000 00000000"), "{args:?}: GOT slot is not 42:\n{got}");
    }
}

/// PR ld/34226: a RISC-V PIE whose GOT and data references all live in
/// `/DISCARD/`ed sections hit an assertion in elfnn-riscv.c. Checks that
/// the upstream `discard` test links as an executable, PIE and shared
/// library.
#[test]
fn pr_34226_discarded_got_and_data_references_link() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv64gc"],
        "discard.s",
        ".text\n.option pic\n.option norvc\n.p2align 3\n.global _start\n_start:\n\tnop\nsym_local:\n\tnop\n\
         .global sym_global\nsym_global:\n\tnop\n.global sym_hidden\n.hidden sym_hidden\nsym_hidden:\n\tnop\n\
         .global sym_global_abs\n.set sym_global_abs, 42\n.global sym_weak_undef\n.weak sym_weak_undef\n\
         .section .discard.got_local, \"ax\"\n\tla x1, sym_local\n\
         .section .discard.got_global, \"ax\"\n\tla x1, sym_global\n\
         .section .discard.local,\"a\"\n.p2align 1\n.quad sym_local\n\
         .section .discard.global,\"a\"\n.p2align 1\n.quad sym_global\n\
         .section .discard.hidden,\"a\"\n.p2align 1\n.quad sym_hidden\n\
         .section .discard.global_abs,\"a\"\n.p2align 1\n.quad sym_global_abs\n\
         .section .discard.weak_undef,\"a\"\n.p2align 1\n.quad sym_weak_undef\n\
         .section .discard._DYNAMIC,\"a\"\n.p2align 1\n.quad _DYNAMIC\n",
    );
    let script = t.path("discard.ld");
    std::fs::write(
        &script,
        "OUTPUT_ARCH(riscv)\nENTRY(_start)\nSECTIONS\n{\n  /DISCARD/ : { *(.discard.*) }\n  . = 0x10000;\n  \
         .text : { *(.text) }\n  . = 0x20000;\n  .got  : { *(.got) *(.got.plt)}\n  . = 0x30000;\n  \
         .data : { *(.data) *(.data.*) }\n}\n",
    )
    .unwrap();
    for mode in [None, Some("-pie"), Some("-shared")] {
        let mut args = vec!["-m", "elf64lriscv", "-T", script.to_str().unwrap()];
        args.extend(mode);
        let out = ld(&args, &[&object], &t.path("out"));
        assert!(out.status.success(), "{mode:?}: {}", String::from_utf8_lossy(&out.stderr));
    }
}
