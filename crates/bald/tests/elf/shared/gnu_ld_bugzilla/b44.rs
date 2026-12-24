//! Batch b44: GNU ld PRs 34003-34227.

use super::*;

/// Type, address, offset, size, entry size, then flags for the named section.
fn section_after_name<'a>(sections: &'a str, name: &str) -> Vec<&'a str> {
    let line = sections
        .lines()
        .find(|line| line.split_whitespace().any(|word| word == name))
        .unwrap_or_else(|| panic!("no section {name}:\n{sections}"));
    line.split(name).nth(1).unwrap().split_whitespace().collect()
}
use bald_test_support_host_tools::skip_unless;

/// The value of the symbol `name` in `readelf -sW` output.
fn b44_symbol(image: &Path, name: &str) -> u64 {
    let symbols = readelf_stdout(&["-sW"], image);
    symbol_by_last_field(&symbols, name).unwrap_or_else(|| panic!("no symbol {name}:\n{symbols}"))
}

/// The address of section `name` in `readelf -SW` output.
fn b44_section_addr(image: &Path, name: &str) -> u64 {
    let sections = readelf_stdout(&["-SW"], image);
    let fields = section_after_name(&sections, name);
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
    skip_unless!(elf_x86_64_host() && glibc_static_available() && have(&["gcc", "ar"]));
    let t = TestDir::new();
    let member = gcc_with(&t, &["-O1"], "fe.c", "int feclearexcept(int e) { return e & 0; }\n");
    let real = t.path("libfereal.a");
    checked(Command::new("ar").arg("rcs").arg(&real).arg(&member));
    t.write("libfe.a", format!("GROUP ( {} )\n", real.display()));
    t.write(
        "main.c",
        "#include <stdio.h>\n#include <fenv.h>\nint main(void) {\n  feclearexcept(FE_ALL_EXCEPT);\n  \
         printf(\"PASS\\n\");\n  return 0;\n}\n",
    );
    let exe = t.path("pr34088");
    driver(&t, "gcc")
        .args(["-static", "-flto", "-O0", "main.c", "-L."])
        .args(["-lfe", "-o"])
        .arg(&exe)
        .checked_output();
    let ran = run(&exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "PASS\n", "{:?}", ran.status);
}

/// PR ld/34102: `__exidx_start` could end up below `.ARM.exidx` when
/// `.ARM.extab` had an odd size, breaking the unwinder's table search.
/// Checks that the bounds match `.ARM.exidx` after a 2-byte `.ARM.extab`.
#[test]
fn pr_34102_exidx_start_is_the_exidx_section_after_odd_extab() {
    let Some(t) = fixture(&["arm-linux-gnueabihf-as"]) else { return };
    let object = arm_asm(
        &t,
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
    let Some(t) = fixture(&["riscv64-linux-gnu-as", "qemu-riscv64-static"]) else { return };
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
        let script = t.write(
            "l.ld",
            format!(
                "SECTIONS {{\n  . = 0x10000000;\n  .text : {{ *(.text*) }}\n  . = 0x10001ffc;\n  \
                 .sdata : {{ *(.sdata*) }}\n  __global_pointer$ = {gp:#x};\n}}\n"
            ),
        );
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
    let Some(t) = TestDir::x86_64() else { return };
    let object = native_asm(
        &t,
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
        t.write("pr34165.c", SOURCE);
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
    let Some(t) = fixture(&["riscv64-linux-gnu-as"]) else { return };
    let rv32 = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv32ic", "-mabi=ilp32"],
        "c32.s",
        "\t.option nopic\n\t.text\n\t.align 1\n\t.globl _start\n\t.type _start, @function\n_start:\n\
         \tlui a0, %hi(foo)\n\taddi a0, a0, %lo(foo)\n\t.skip 0x7f8\nfoo:\n\tret\n\t.size _start, .-_start\n",
    );
    let script = t.write("layout.ld", "ENTRY(_start)\nSECTIONS {\n  .text 0x00000000 : {\n    *(.text*)\n  }\n}\n");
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
    let Some(t) = fixture(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"]) else { return };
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
        let script_path = t.write(&format!("{name}.ld"), script);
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
    let Some(t) = fixture(&["riscv64-linux-gnu-as"]) else { return };
    let object = riscv64_asm(
        &t,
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
    let Some(t) = fixture(&["riscv64-linux-gnu-as"]) else { return };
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
    let script = t.write(
        "discard.ld",
        "OUTPUT_ARCH(riscv)\nENTRY(_start)\nSECTIONS\n{\n  /DISCARD/ : { *(.discard.*) }\n  . = 0x10000;\n  \
         .text : { *(.text) }\n  . = 0x20000;\n  .got  : { *(.got) *(.got.plt)}\n  . = 0x30000;\n  \
         .data : { *(.data) *(.data.*) }\n}\n",
    );
    for mode in [None, Some("-pie"), Some("-shared")] {
        let mut args = vec!["-m", "elf64lriscv", "-T", script.to_str().unwrap()];
        args.extend(mode);
        let out = ld(&args, &[&object], &t.path("out"));
        assert!(out.status.success(), "{mode:?}: {}", String::from_utf8_lossy(&out.stderr));
    }
}

/// PR ld/34003: `-z separate-code --rosegment` put the ELF headers and
/// read-only data such as `.note.gnu.build-id` in the executable segment;
/// the fix places code after the read-only data. Checks that the segment
/// holding the ELF headers is not executable and that there are R, R E and
/// RW segments.
#[test]
fn pr_34003_rosegment_keeps_headers_out_of_the_code_segment() {
    let Some(t) = TestDir::x86_64() else { return };
    let object = native_asm(
        &t,
        "a.s",
        ".section .rodata,\"a\",%progbits\n.globl fx1\n.type fx1,%object\nfx1: .zero 20\n\
         .section .data.rel.ro,\"aw\",%progbits\n.globl px1\npx1: .dc.a fx1\n\
         .text\n.globl _start\n_start: .dc.a 0\n",
    );
    let lib = t.path("lib.so");
    let out = ld(&["-shared", "-z", "separate-code", "-z", "relro", "--rosegment"], &[&object], &lib);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let loads = b44_loads(&lib);
    let headers = loads.iter().find(|line| line.split_whitespace().nth(1) == Some("0x000000")).unwrap();
    assert!(!headers.contains("R E"), "ELF headers are in the code segment:\n{loads:#?}");
    for flags in [" R ", " R E ", " RW "] {
        assert!(loads.iter().any(|line| line.contains(flags)), "no{flags}LOAD:\n{loads:#?}");
    }
}
/// PR ld/34024: an output `.rodata` that a linker script fills only with a
/// data statement (`LONG`) came out writable (`WA`). Checks that `.rodata`
/// stays read-only in both `-r` and a final link.
#[test]
fn pr_34024_script_filled_rodata_is_not_writable() {
    let Some(t) = TestDir::x86_64() else { return };
    let object = gcc(&t, "hello.c", "int mymod_init(void) { return 0; }\n");
    let partial = t.write("partial.ld", "SECTIONS { .rodata : ALIGN(4) { __crc_hello = .; LONG(0x05d25769); } }\n");
    let relocatable = t.path("r.o");
    let out = ld(&["-r", "-T", partial.to_str().unwrap()], &[&object], &relocatable);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let flags = b44_section_flags(&relocatable, ".rodata");
    assert!(flags.contains('A') && !flags.contains('W'), "-r .rodata flags {flags:?}");

    let full = t.write(
        "full.ld",
        "SECTIONS { .text : { *(.text) } .rodata : ALIGN(4) { __crc_hello = .; LONG(0x05d25769); } }\n",
    );
    let exe = t.path("exe");
    let out = ld(&["-e", "mymod_init", "-T", full.to_str().unwrap()], &[&object], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let flags = b44_section_flags(&exe, ".rodata");
    assert!(flags.contains('A') && !flags.contains('W'), "final .rodata flags {flags:?}");
}
/// PR ld/34174 (and its repost 34217): RISC-V relaxation turned a `tail`
/// inside an `.option norvc` region into a 16-bit `c.j`; without spare
/// bytes before a following norvc `.balign 8` (padded with 4-byte nops) the
/// link then failed for want of alignment padding. Checks the unbuffered
/// form links with `foo` 8-aligned and that the norvc call site keeps a
/// 32-bit instruction.
#[test]
fn pr_34174_relaxation_respects_local_norvc() {
    skip_unless!(have(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"]));
    const HEAD: &str = ".option rvc\n.globl _start\n_start:\n  add a0, a0, a1\n  add a1, a1, a2\n  .balign 4\n\
                        .option norvc\n  add a0, a1, a2\n  tail foo\n";
    const TAIL: &str = "  .balign 8\nfoo:\n  ret\n";
    let t = TestDir::new();
    let unbuffered = gas(&t, "riscv64-linux-gnu-as", &["-march=rv64imac"], "u.s", &format!("{HEAD}{TAIL}"));
    let exe = t.path("u");
    let out = ld(&["-m", "elf64lriscv", "--relax"], &[&unbuffered], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(b44_symbol(&exe, "foo") % 8, 0);

    let buffered = gas(&t, "riscv64-linux-gnu-as", &["-march=rv64imac"], "b.s", &format!("{HEAD}  .space 4\n{TAIL}"));
    let exe = t.path("b");
    let out = ld(&["-m", "elf64lriscv", "--relax"], &[&buffered], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(b44_symbol(&exe, "foo") % 8, 0);
    let disassembly = b44_riscv_disassembly(&exe);
    let mut lines = disassembly.lines().skip_while(|line| !line.contains("add\ta0,a1,a2"));
    lines.next().expect("norvc add");
    let site = lines.next().expect("call site");
    let encoding = site.split('\t').nth(1).unwrap().trim();
    assert_eq!(encoding.len(), 8, "compressed instruction in a norvc region: {site}\n{disassembly}");
}
/// PR ld/34174 at every region boundary: whatever `.option rvc` and `.option
/// norvc` regions surround it, and whether it is its region's first
/// instruction, a relaxed `tail` is short exactly where the region allows it.
#[test]
fn pr_34174_each_region_decides_for_its_own_first_instruction() {
    skip_unless!(have(&["riscv64-linux-gnu-as"]));
    let mut source = String::from(".text\n.globl _start\n_start:\n");
    let mut sites = Vec::new();
    for regions in 0..8 {
        for first in [true, false] {
            for region in 0..3 {
                let full = regions >> region & 1 == 1;
                let site = format!("site{}", sites.len());
                let (option, lead) = (if full { "norvc" } else { "rvc" }, if first { "" } else { "add a0, a0, a1\n" });
                source.push_str(&format!(".option {option}\n{lead}{site}: tail foo\n"));
                sites.push((site, full));
            }
        }
    }
    source.push_str("foo: ret\n");
    let t = TestDir::new();
    for (march, emulation) in [("-march=rv64imac", "elf64lriscv"), ("-march=rv32imac", "elf32lriscv")] {
        let flags = [march, if emulation == "elf32lriscv" { "-mabi=ilp32" } else { "-mabi=lp64" }];
        let object = gas(&t, "riscv64-linux-gnu-as", &flags, "regions.s", &source);
        let exe = linked(t.path("regions"), &["-m", emulation, "--relax"], &[&object]);
        let symbols = readelf_stdout(&["-sW"], &exe);
        for (site, full) in &sites {
            let address = symbol_by_last_field(&symbols, site).unwrap();
            let low = bald_test_support_base::elf_tools::read_at_va(&exe, address, 1)[0];
            assert_eq!(low & 3 == 3, *full, "{emulation}: {site} of\n{source}");
        }
    }
}
/// PR ld/34175 (and its repost 34218): after `ld -r`, relaxing a call
/// before a non-relaxable `.balign 8` region moved its label `b0` off its
/// 8-byte alignment. Checks `b0` stays 8-aligned in one-stage and
/// two-stage links.
#[test]
fn pr_34175_partial_link_keeps_norelax_alignment_after_relaxation() {
    let Some(t) = fixture(&["riscv64-linux-gnu-as"]) else { return };
    let flags = ["-march=rv64imac"];
    let a = gas(
        &t,
        "riscv64-linux-gnu-as",
        &flags,
        "a.s",
        ".globl _start\n_start:\n  call foo\n.section .text1,\"ax\"\n.globl foo\nfoo:\n  ret\n",
    );
    let b = gas(
        &t,
        "riscv64-linux-gnu-as",
        &flags,
        "b.s",
        ".option push\n.option norelax\n.balign 8\nb0:\n  .word 0x3a393837\n.option pop\n",
    );
    let one = t.path("one");
    let out = ld(&["-m", "elf64lriscv", "--relax"], &[&a, &b], &one);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(b44_symbol(&one, "b0") % 8, 0, "one-stage");

    let partial = t.path("ab.o");
    let out = ld(&["-m", "elf64lriscv", "-r"], &[&a, &b], &partial);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let two = t.path("two");
    let out = ld(&["-m", "elf64lriscv", "--relax"], &[&partial], &two);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(b44_symbol(&two, "b0") % 8, 0, "two-stage");
}
/// PR ld/34184: `-z max-page-size` above the default image base rounded a
/// position-dependent executable's base down to 0, so it could not be
/// mapped; the fix raises the default base to the page size. Checks that
/// such executables run (dynamic and static x86-64, static RISC-V).
#[test]
fn pr_34184_max_page_size_above_image_base_still_runs() {
    const SOURCE: &str = "#include <stdio.h>\nint main() {\n  printf(\"PASS\\n\");\n  return 0;\n}\n";
    if elf_x86_64_host() && have(&["gcc"]) {
        let t = TestDir::new();
        t.write("pr34184.c", SOURCE);
        let mut variants = vec![vec!["-no-pie"]];
        if glibc_static_available() {
            variants.push(vec!["-static", "-no-pie"]);
        }
        for flags in variants {
            let exe = t.path("pr34184");
            let out = driver(&t, "gcc")
                .args(&flags)
                .args(["-Wl,-z,max-page-size=0x800000", "pr34184.c", "-o"])
                .arg(&exe)
                .output()
                .unwrap();
            assert!(out.status.success(), "{flags:?}: {}", String::from_utf8_lossy(&out.stderr));
            let ran = run(&exe);
            assert_eq!(String::from_utf8_lossy(&ran.stdout), "PASS\n", "{flags:?}: {:?}", b44_loads(&exe));
        }
    }
    if have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        let t = TestDir::new();
        t.write("pr34184.c", SOURCE);
        let exe = t.path("pr34184-rv");
        driver(&t, "riscv64-linux-gnu-gcc")
            .args(["-static", "-no-pie", "-Wl,-z,max-page-size=0x200000", "pr34184.c", "-o"])
            .arg(&exe)
            .checked_output();
        let ran = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "PASS\n", "{:?}", b44_loads(&exe));
    }
}
/// PR ld/34151 (pr29655 on SPARC, also RISC-V, s390, m68k): a non-PIE
/// executable built from PIC code that only takes a library function's
/// address through the GOT got a canonical PLT entry, so the library's
/// hidden alias compared unequal to the pointer it was passed. Checks that
/// the comparison in the library succeeds at run time.
#[test]
fn pr_34151_got_only_address_of_library_function_needs_no_canonical_plt() {
    const LIB: &str = "#include <stdio.h>\ntypedef void Fn();\n\
                       void __attribute__((visibility(\"hidden\"))) fun(void) {}\n\
                       extern void fun_public() __attribute__((alias(\"fun\")));\n\
                       void call_callback(Fn *callback) {\n  if (callback == fun) printf(\"PASS\\n\");\n  \
                       else printf(\"FAIL\\n\");\n  callback();\n}\n";
    const MAIN: &str = "typedef void Fn();\nvoid fun_public(void);\nvoid call_callback(Fn *callback);\n\
                        int main() {\n  fun_public();\n  call_callback(fun_public);\n  return 0;\n}\n";
    let mut failures = Vec::new();
    for (compiler, qemu) in [
        ("riscv64-linux-gnu-gcc", "qemu-riscv64-static"),
        ("s390x-linux-gnu-gcc", "qemu-s390x-static"),
        ("m68k-linux-gnu-gcc", "qemu-m68k-static"),
        ("sparc64-linux-gnu-gcc", "qemu-sparc64-static"),
        ("aarch64-linux-gnu-gcc", "qemu-aarch64-static"),
    ] {
        if !have(&[compiler, qemu]) {
            continue;
        }
        let t = TestDir::new();
        t.write("a.c", LIB);
        t.write("b.c", MAIN);
        let lib = t.path("libp.so");
        let out = driver(&t, compiler).args(["-fPIC", "-shared", "a.c", "-o"]).arg(&lib).output().unwrap();
        assert!(out.status.success(), "{compiler}: {}", String::from_utf8_lossy(&out.stderr));
        let exe = t.path("pr29655");
        let out = driver(&t, compiler)
            .args(["-fPIC", "-no-pie", "b.c"])
            .arg(&lib)
            .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(out.status.success(), "{compiler}: {}", String::from_utf8_lossy(&out.stderr));
        let triple = compiler.trim_end_matches("-gcc");
        let ran = qemu_run(qemu, &format!("/usr/{triple}"), &exe);
        let stdout = String::from_utf8_lossy(&ran.stdout).into_owned();
        if stdout != "PASS\n" {
            failures.push(format!("{triple}: {stdout:?} {}", String::from_utf8_lossy(&ran.stderr)));
        }
    }
    assert!(failures.is_empty(), "function pointer equality broken:\n{}", failures.join("\n"));
}

/// The `LOAD` lines of `readelf -lW` output.
fn b44_loads(image: &Path) -> Vec<String> {
    readelf_stdout(&["-lW"], image)
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .map(str::to_owned)
        .collect()
}
/// The flags column of section `name` in `readelf -SW` output.
fn b44_section_flags(image: &Path, name: &str) -> String {
    let sections = readelf_stdout(&["-SW"], image);
    let fields = section_after_name(&sections, name);
    if fields[5].chars().all(|c| c.is_ascii_digit()) { String::new() } else { fields[5].to_owned() }
}
