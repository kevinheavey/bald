//! Batch b40: GNU ld PRs 32372-32772.

use super::*;

/// The value each instruction of `function` in `objdump -dw` output puts in
/// its destination register: an immediate, a `lea` target, or the 64-bit GOT
/// word a `(%rip)` memory operand reads (from `objdump -s -j .got`); 32-bit
/// destinations keep the low half.
fn b40_loaded_values(disassembly: &str, got_dump: &str, function: &str) -> Vec<u64> {
    let mut got = std::collections::HashMap::new();
    for line in got_dump.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let Some(Ok(start)) = fields.first().map(|f| u64::from_str_radix(f, 16)) else {
            continue;
        };
        let mut at = start;
        for group in fields.iter().skip(1).take(4) {
            if group.len() % 2 != 0 || u64::from_str_radix(group, 16).is_err() {
                break;
            }
            for i in (0..group.len()).step_by(2) {
                got.insert(at, u8::from_str_radix(&group[i..i + 2], 16).unwrap());
                at += 1;
            }
        }
    }
    let word = |address: u64| {
        (0..8).fold(0u64, |value, i| value | u64::from(*got.get(&(address + i)).expect("GOT byte")) << (8 * i))
    };
    let hex_after = |text: &str, marker: &str| {
        let rest = &text[text.find(marker).unwrap() + marker.len()..];
        let digits: String = rest.chars().take_while(char::is_ascii_hexdigit).collect();
        u64::from_str_radix(&digits, 16).unwrap()
    };
    let header = format!("<{function}>:");
    let mut values = Vec::new();
    let mut inside = false;
    for line in disassembly.lines() {
        if line.ends_with(&header) {
            inside = true;
            continue;
        }
        if !inside {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 3 {
            break;
        }
        let insn = fields[2].trim();
        let mut value = if insn.contains("(%rip)") {
            let target = hex_after(insn, "# ");
            if insn.starts_with("lea") { target } else { word(target) }
        } else {
            hex_after(insn, "$0x")
        };
        if insn.split('#').next().unwrap().trim_end().ends_with("%eax") {
            value &= 0xffff_ffff;
        }
        values.push(value);
    }
    values
}

/// PR ld/32387: with -fno-plt, GCC calls __tls_get_addr through an inline
/// PLT sequence, bypassing the PLT stub that handles the optimised
/// module-id-0 TLS argument that ld told ld.so to expect, so the program
/// crashed. Checks a -fno-plt local-dynamic TLS library works under qemu.
#[test]
fn pr_32387_ppc64_tls_get_addr_through_inline_plt_call() {
    if !have(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "powerpc64le-linux-gnu-gcc",
        &["-O2", "-fPIC", "-fno-plt"],
        "lib.c",
        "unsigned long *dsofunc_ld(void) {\n\
         static _Thread_local __attribute((tls_model(\"local-dynamic\"))) unsigned long v = 0xdeadbeef;\n\
         return &v;\n}\n\
         unsigned long *dsofunc_gd(void) {\n  static _Thread_local unsigned long w = 0xcafe;\n  return &w;\n}\n",
    );
    let lib = t.path("libtls.so");
    let out = driver(&t, "powerpc64le-linux-gnu-gcc").arg("-shared").arg(&object).arg("-o").arg(&lib).output();
    assert_success(&out.unwrap());
    write(
        &t,
        "m.c",
        "unsigned long *dsofunc_ld(void);\nunsigned long *dsofunc_gd(void);\n\
         int main(void) { return *dsofunc_ld() == 0xdeadbeef && *dsofunc_gd() == 0xcafe ? 0 : 1; }\n",
    );
    let exe = t.path("m");
    let out = driver(&t, "powerpc64le-linux-gnu-gcc")
        .arg("m.c")
        .arg(&lib)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let result = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(0), "{}", String::from_utf8_lossy(&result.stderr));
}

/// PR ld/32433: a `-shared -nostdlib` link (no crtend.o) left `.eh_frame`
/// without the zero terminator that glibc's unwinder expects.
/// Checks the output `.eh_frame` ends with a ZERO terminator.
#[test]
fn pr_32433_eh_frame_terminator_without_crtend() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &["-fPIC", "-O0"], "x.c", "void foo(void) {}\n");
    let lib = t.path("libfoo.so");
    assert_success(&ld(&["-shared"], &[&object], &lib));
    let frames = readelf_stdout(&["--debug-dump=frames"], &lib);
    assert!(frames.contains("FDE"), "{frames}");
    assert!(frames.trim_end().ends_with("ZERO terminator"), "{frames}");
}

/// PR ld/32491: an empty `.debug_str` (which GCC emitted after a gas change)
/// made `--compress-debug-sections` links fail with "final close failed:
/// invalid operation". Checks relocatable and final links succeed.
#[test]
fn pr_32491_compress_debug_sections_with_empty_debug_str() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "a.s",
        ".text\n.globl _start\n_start: ret\n.section .debug_str,\"MS\",%progbits,1\n\
         .section .debug_info,\"\",%progbits\n.long 0\n.section .note.GNU-stack,\"\",%progbits\n",
    );
    for mode in ["zlib", "zlib-gabi"] {
        let flag = format!("--compress-debug-sections={mode}");
        let relocatable = t.path(&format!("r-{mode}.o"));
        assert_success(&ld(&["-r", flag.as_str()], &[&object], &relocatable));
        let exe = t.path(&format!("e-{mode}"));
        assert_success(&ld(&[flag.as_str()], &[&relocatable], &exe));
        let sections = readelf_stdout(&["-SW"], &exe);
        assert!(sections.contains(".debug_info"), "{sections}");
    }
}

/// PR ld/32499: on RISC-V a shared library's R_RISCV_64 against an IFUNC
/// was not sorted after the relocations its resolver depends on, so the
/// resolver ran before `pz` was relocated and the program crashed (the
/// RISC-V half of PR 18841). Checks the pr18841 test runs, lazy and -z now.
#[test]
fn pr_32499_riscv_ifunc_relocation_after_resolver_dependencies() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fno-PIE"],
        "a.c",
        "#include <stdio.h>\nextern void test(void);\nvoid zoo(){}\n\
         int main() { test(); printf(\"OK\\n\"); return 0; }\n",
    );
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fPIC"],
        "c.c",
        "void foo() __attribute__((ifunc(\"resolve_foo\")));\nstatic void foo_impl() {}\n\
         extern void zoo(void);\nvoid (*pz)(void) = zoo;\n\
         void test() { void (*pg)(void) = foo; pg(); }\n\
         static void* resolve_foo() { pz(); return foo_impl; }\n",
    );
    let variants: [(&str, &[&str]); 2] = [("lazy", &[]), ("now", &["-Wl,-z,now"])];
    for (name, flags) in variants {
        let lib = t.path(&format!("libc-{name}.so"));
        let mut command = driver(&t, "riscv64-linux-gnu-gcc");
        let out = command.arg("-shared").args(flags).arg(&object).arg("-o").arg(&lib).output();
        assert_success(&out.unwrap());
        let exe = t.path(&format!("m-{name}"));
        let out = driver(&t, "riscv64-linux-gnu-gcc")
            .arg("-no-pie")
            .arg(&main)
            .arg(&lib)
            .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
            .arg("-o")
            .arg(&exe)
            .output();
        assert_success(&out.unwrap());
        let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "OK\n", "{name}: {}", readelf_stdout(&["-rW"], &lib));
    }
}

/// PR ld/32572: on AArch64, `-z force-bti` with `-Ttext-segment` wrote
/// garbage PLT entries (the BTI stub's fixups were applied at the wrong
/// place). Checks a call through the PLT works for PIE and non-PIE, lazy
/// and -z now.
#[test]
fn pr_32572_aarch64_force_bti_with_text_segment_plt() {
    if !have(&["aarch64-linux-gnu-as", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let main = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "x.s",
        "\t.text\n\t.global _start\n\t.type _start, %function\n_start:\n\thint 34\n\tbl foo\n\
         \tmov x8, #93\n\tsvc #0\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let foo = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "foo.s",
        "\t.text\n\t.global foo\n\t.type foo, %function\nfoo:\n\tmov w0, #42\n\tret\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let lib = t.path("libfoo.so");
    assert_success(&ld(&["-m", "aarch64linux", "-shared"], &[&foo], &lib));
    let rpath = t.dir.path().to_str().unwrap();
    for pie in ["-pie", "-no-pie"] {
        for bind in ["now", "lazy"] {
            let exe = t.path(&format!("x{pie}-{bind}"));
            let args = [
                "-m",
                "aarch64linux",
                pie,
                "-z",
                bind,
                "-z",
                "force-bti",
                "-Ttext-segment=0x400000",
                "-dynamic-linker",
                "/lib/ld-linux-aarch64.so.1",
                "-rpath",
                rpath,
            ];
            assert_success(&ld(&args, &[&main, &lib], &exe));
            let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
            if result.status.code() != Some(42) {
                panic!("{pie} {bind}: {:?}\n{}", result.status, objdump(&["-dw", "-j", ".plt"], &exe));
            }
        }
    }
}

/// PR ld/32591: GOTPCREL relaxation was decided before layout, so a load
/// whose relaxed form could not reach (or whose immediate did not fit) the
/// final address failed with "failed to convert GOTPCREL relocation;
/// relink with --no-relax". Checks the upstream pr32591-1a and pr32591-3
/// layouts link and every instruction loads the right value, whether it
/// was relaxed or kept its GOT slot.
#[test]
fn pr_32591_gotpcrel_relaxation_out_of_range_keeps_working() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let flags = ["--64", "-mrelax-relocations=yes"];
    let common = ["-melf_x86_64", "-z", "max-page-size=0x1000", "-z", "separate-code", "-T"];
    let first = gas(
        &t,
        "as",
        &flags,
        "one.s",
        ".section .text.foo,\"ax\"\n.globl _foo\n.type _foo, @function\n_foo:\n\
         movl __start_data@GOTPCREL(%rip), %eax\naddq foo_1@GOTPCREL(%rip), %rax\naddq foo@GOTPCREL(%rip), %rax\n\
         .section .text,\"ax\"\n.globl _start\n.type _start, @function\n_start:\n\
         movl __stop_data@GOTPCREL(%rip), %eax\nmovq __stop_data@GOTPCREL(%rip), %rax\n\
         movq __stop_data@GOTPCREL(%rip), %rax\nmovl __stop_data@GOTPCREL(%rip), %eax\n\
         .section foo,\"aw\",@progbits\n.space 1\nfoo_1:\n.space 1\n.section data,\"aw\",@progbits\n.space 13\n",
    );
    write(
        &t,
        "one.t",
        "SECTIONS {\n  .text.foo 0x100000 : { *(.text.foo) }\n  .text 0x200000 : { *(.text) }\n\
         .got 0x300000 : { *(.got) }\n  foo 0x7fffffff : { *(foo) }\n  data 0x80200000 : { *(data) }\n}\n",
    );
    let script = t.path("one.t");
    let exe = t.path("one");
    let stderr = assert_success(&ld(&[&common[..], &[script.to_str().unwrap()][..]].concat(), &[&first], &exe));
    assert!(!stderr.contains("failed to convert"), "{stderr}");
    let disassembly = objdump(&["-dw"], &exe);
    let got = objdump(&["-s", "-j", ".got"], &exe);
    let foo_values = b40_loaded_values(&disassembly, &got, "_foo");
    assert_eq!(foo_values, [0x8020_0000, 0x8000_0000, 0x7fff_ffff], "{disassembly}");
    assert_eq!(b40_loaded_values(&disassembly, &got, "_start"), [0x8020_000d; 4], "{disassembly}");

    let second = gas(
        &t,
        "as",
        &flags,
        "three.s",
        ".text\n.globl _start\n.type _start, @function\n_start:\n\
         movq foo@GOTPCREL(%rip), %rax\naddq foo@GOTPCREL(%rip), %rbx\n",
    );
    write(
        &t,
        "three.t",
        "SECTIONS {\n  .text 0xf0000000 : { *(.text) }\n  .got 0xff300000 : { *(.got) }\n  foo = .;\n}\n",
    );
    let script = t.path("three.t");
    let exe = t.path("three");
    let stderr = assert_success(&ld(&[&common[..], &[script.to_str().unwrap()][..]].concat(), &[&second], &exe));
    assert!(!stderr.contains("failed to convert"), "{stderr}");
    let symbols = nm(&[], &exe);
    let foo = symbols
        .lines()
        .find_map(|line| line.strip_suffix(" foo").and_then(|l| l.split_whitespace().next()))
        .map(|value| u64::from_str_radix(value, 16).unwrap())
        .expect("foo");
    let disassembly = objdump(&["-dw"], &exe);
    let got = objdump(&["-s", "-j", ".got"], &exe);
    assert_eq!(b40_loaded_values(&disassembly, &got, "_start"), [foo, foo], "{disassembly}");
}

/// PR ld/32603: `ld -w -o PATH` with an output file that cannot be created
/// crashed in bfd_set_format. Checks a clean diagnostic, with and without
/// inputs.
#[test]
fn pr_32603_uncreatable_output_with_w_is_a_clean_error() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "a.s", ".globl _start\n_start: ret\n");
    write(&t, "afile", "");
    let output = t.path("afile").join("out");
    let stderr = rejected(&ld(&["-w"], &[&object], &output));
    assert!(stderr.contains("afile"), "{stderr}");
    rejected(&ld(&["-w"], &[], &output));
}

/// PR ld/32659: under LTO the ARM backend sized the PLT before it saw the
/// object's build attributes, so a Thumb-only (M-profile) shared object
/// got PLT entries at the wrong offsets and calls landed in padding.
/// Checks, with and without -flto, that the call enters a Thumb PLT entry
/// at its first instruction and that the entry addresses the JUMP_SLOT.
#[test]
fn pr_32659_arm_thumb_only_plt_under_lto() {
    if !have(&["arm-linux-gnueabihf-gcc", "arm-linux-gnueabihf-objdump"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "p.c", "extern void foo(void);\nvoid _start(void) {\n    foo();\n}\n");
    for lto in [false, true] {
        let lib = t.path(if lto { "lto.so" } else { "plain.so" });
        let mut command = driver(&t, "arm-linux-gnueabihf-gcc");
        command.args([
            "-O2",
            "-fPIC",
            "-ffreestanding",
            "-nostdlib",
            "-mthumb",
            "-mcpu=cortex-m4",
            "-mfloat-abi=soft",
            "--entry=_start",
            "-shared",
            "p.c",
        ]);
        if lto {
            command.arg("-flto");
        }
        assert_success(&command.arg("-o").arg(&lib).output().unwrap());
        let disassembly = tool_stdout("arm-linux-gnueabihf-objdump", &["-d"], &lib);
        let relocs = readelf_stdout(&["-rW"], &lib);
        let slot = relocs
            .lines()
            .find(|line| line.contains("R_ARM_JUMP_SLOT"))
            .and_then(|line| u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).ok())
            .unwrap_or_else(|| panic!("no JUMP_SLOT:\n{relocs}"));
        let address = |line: &str| u64::from_str_radix(line.split(':').next().unwrap().trim(), 16).unwrap();
        let immediate = |line: &str| {
            let text = line.split('#').nth(1).unwrap();
            text.split_whitespace().next().unwrap().parse::<u64>().unwrap()
        };
        let lines: Vec<&str> = disassembly.lines().collect();
        let movw = lines
            .iter()
            .position(|l| l.contains("movw\tip, #"))
            .unwrap_or_else(|| panic!("no Thumb PLT entry:\n{disassembly}"));
        assert!(lines[movw + 1].contains("movt\tip, #"), "{disassembly}");
        assert!(lines[movw + 2].contains("add\tip, pc"), "{disassembly}");
        let ip = (immediate(lines[movw + 1]) << 16 | immediate(lines[movw])) + address(lines[movw + 2]) + 4;
        assert_eq!(ip & 0xffff_ffff, slot, "lto={lto}\n{disassembly}");
        let start =
            lines.iter().position(|l| l.ends_with("<_start>:")).unwrap_or_else(|| panic!("no _start:\n{disassembly}"));
        let call = lines[start + 1].split('\t').nth(3).unwrap().split_whitespace().next().unwrap();
        assert_eq!(u64::from_str_radix(call, 16).unwrap(), address(lines[movw]), "lto={lto}\n{disassembly}");
    }
}

/// PR ld/32664: an SHF_ALLOC section named `.debug_info` beside an ordinary
/// one made `--compress-debug-sections` confuse the output section names
/// and crash (assertion in elf-strtab.c). Checks the link succeeds, the
/// allocated copy stays uncompressed and only the debug one is compressed.
#[test]
fn pr_32664_allocated_debug_info_with_compress_debug_sections() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let alloc = gas(
        &t,
        "as",
        &["--64"],
        "a.s",
        ".text\n.globl _start\n_start: ret\n.section .debug_info,\"a\",@progbits\n.fill 200, 1, 0x41\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let debug = gas(
        &t,
        "as",
        &["--64"],
        "b.s",
        ".section .debug_info,\"\",@progbits\n.fill 300, 1, 0x42\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let exe = t.path("e");
    assert_success(&ld(&["--compress-debug-sections=zlib-gabi"], &[&alloc, &debug], &exe));
    let sections = readelf_stdout(&["-SW"], &exe);
    // Name, type, address, offset, size, entsize, flags, ...
    let rows: Vec<Vec<&str>> = sections
        .lines()
        .filter(|line| line.contains(" .debug_info "))
        .map(|line| line.split(']').nth(1).unwrap().split_whitespace().collect())
        .collect();
    let allocated: Vec<_> = rows.iter().filter(|row| row[6].contains('A')).collect();
    assert_eq!(allocated.len(), 1, "{sections}");
    assert_eq!(allocated[0][4], "0000c8", "{sections}");
    assert!(!allocated[0][6].contains('C'), "{sections}");
    assert!(rows.iter().any(|row| !row[6].contains('A') && row[6].contains('C')), "{sections}");
}

/// PR ld/32690: a PIE with -z now copying large aligned read-only data from
/// a shared library made the RELRO end move backwards and hit an internal
/// error in ldlang.c. Checks the upstream pr32690 test links and runs.
#[test]
fn pr_32690_pie_now_copy_relocated_rodata() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "pr32690.h",
        "struct data1\n{\n  char c[0x1000];\n} __attribute__ ((aligned (128)));\n\n\
         struct data2\n{\n  char c[872];\n};\n\nextern const struct data1 d1[];\nextern const struct data2 d2;\n\
         extern const char c1[];\n\nextern const int var0;\nextern const int var1;\nextern const int var2;\n",
    );
    let mut lib = String::from(
        "#include \"pr32690.h\"\n\nconst struct data1 d1[44];\nconst char c1[2748];\n\n\
         const int var0 = 1;\nconst int var1 = 1;\nconst int var2 = 1;\nconst struct data2 d2;\n",
    );
    let mut main = String::from(
        "#include <stdio.h>\n#include <string.h>\n#include \"pr32690.h\"\n\n\
         static const char * const phdr_types[] =\n{\n  \"PT_NULL\", \"PT_LOAD\", \"PT_DYNAMIC\", \"PT_PHDR\"\n};\n\n\
         int\nmain (int argc, char **argv)\n{\n  unsigned int i = 0, j;\n  i += d1[0].c[0] + c1[0];\n  i += d2.c[0];\n",
    );
    for n in 0..422 {
        lib.push_str(&format!("\nvoid\nfunc{n} (void)\n{{\n}}\n"));
        main.push_str(&format!("\n  extern void func{n} (void);\n  func{n} ();\n"));
    }
    main.push_str(
        "\n  i += var0;\n  i += var1;\n  i += var2;\n\n  for (j = 0;\n\
         j < sizeof phdr_types / sizeof phdr_types[0];\n\
         j++)\n    if (strcmp (argv[0], phdr_types[j]) == 0)\n      i++;\n\n\
         if (i == 3)\n    printf (\"PASS\\n\");\n\n  return 0;\n}\n",
    );
    write(&t, "pr32690b.c", &lib);
    write(&t, "pr32690a.c", &main);
    let so = t.path("pr32690.so");
    let out = driver(&t, "gcc").args(["-shared", "-O2", "-fPIC", "pr32690b.c", "-o"]).arg(&so).output();
    assert_success(&out.unwrap());
    let exe = t.path("pr32690");
    let out = driver(&t, "gcc")
        .args(["-O2", "-fPIE", "-pie", "-Wl,-z,now", "pr32690a.c"])
        .arg(&so)
        .arg(format!("-Wl,-R,{}", t.dir.path().display()))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let result = run(&exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n");
}

/// PR ld/32718: RISC-V relaxation turned a PC-relative store in a
/// static PIE into an x0-relative (absolute) one whenever the target's
/// link-time address was below 2 KiB, which breaks once the PIE is moved.
/// Checks PIE and shared outputs keep the store PC-relative.
#[test]
fn pr_32718_riscv_pie_relaxation_keeps_pc_relative_addressing() {
    if !have(&["riscv64-linux-gnu-gcc", "riscv64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-O3", "-fpie"],
        "main.c",
        "volatile unsigned temp;\nint main(void) { temp = 0x12345678; return 0; }\n",
    );
    write(
        &t,
        "link.ld",
        "ENTRY(main)\nSECTIONS {\n  .text : { *(.text .text.*) }\n\
         .rodata : ALIGN(16) { *(.srodata .srodata.*) *(.rodata .rodata.*) }\n\
         .data ALIGN(16): { _data_start = .; *(.got .got.*) *(.sdata .sdata.*) *(.data .data.*) }\n\
         .bss ALIGN(16): { _bss_start = .; *(.sbss .sbss.*) *(.bss .bss.*) _bss_end = .; }\n}\n",
    );
    let script = t.path("link.ld");
    let kinds: [&[&str]; 2] = [&["-pie", "--no-dynamic-linker"], &["-shared"]];
    for kind in kinds {
        let out = t.path("m.elf");
        let args = [&["-m", "elf64lriscv", "-T", script.to_str().unwrap()][..], kind].concat();
        assert_success(&ld(&args, &[&object], &out));
        let disassembly = tool_stdout("riscv64-linux-gnu-objdump", &["-d"], &out);
        let store = disassembly
            .lines()
            .find(|line| line.contains("<temp>"))
            .unwrap_or_else(|| panic!("no store to temp:\n{disassembly}"));
        assert!(store.contains("\tsw\t") && !store.contains("(zero)"), "{kind:?}\n{disassembly}");
        assert!(disassembly.contains("auipc"), "{kind:?}\n{disassembly}");
    }
}

/// PR ld/32772: a RISC-V change routing calls to undefined weak functions
/// through the PLT dropped an `h != NULL` check, so CALL relocations
/// against local symbols segfaulted ld. Checks local and undefined weak
/// calls link and run in shared, PIE, dynamic and static outputs.
#[test]
fn pr_32772_riscv_calls_to_local_and_undefined_weak_functions() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let calls = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "w.s",
        "\t.text\n\t.weak missing\n\t.type helper, @function\nhelper:\n\taddi a0, a0, 1\n\tret\n\
         \t.globl call_if\n\t.type call_if, @function\ncall_if:\n\taddi sp, sp, -16\n\tsd ra, 8(sp)\n\
         \tbeqz a0, 1f\n\tcall missing\n1:\tli a0, 40\n\tcall helper\n\tld ra, 8(sp)\n\taddi sp, sp, 16\n\tret\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    write(&t, "m.c", "int call_if(int);\nint main(void) { return call_if(0) == 41 ? 0 : 1; }\n");
    let lib = t.path("libw.so");
    let out = driver(&t, "riscv64-linux-gnu-gcc").arg("-shared").arg(&calls).arg("-o").arg(&lib).output();
    assert_success(&out.unwrap());
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let object = calls.to_str().unwrap();
    let variants: [(&str, [&str; 2]); 4] = [
        ("shared", [lib.to_str().unwrap(), rpath.as_str()]),
        ("exe", ["-no-pie", object]),
        ("pie", ["-pie", object]),
        ("static", ["-static", object]),
    ];
    for (name, flags) in variants {
        let exe = t.path(name);
        let out = driver(&t, "riscv64-linux-gnu-gcc").arg("m.c").args(flags).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert_eq!(result.status.code(), Some(0), "{name}: {}", String::from_utf8_lossy(&result.stderr));
    }
}

/// PR ld/32443: in a shared library, a GOT load of a hidden absolute symbol
/// (`PROVIDE_HIDDEN (value = 42)`) got the load address added: its GOT slot
/// took an R_X86_64_RELATIVE (or the load was relaxed to a PC-relative lea).
/// Checks the library returns 42 both with and without relaxation.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 32443): x86-64 -shared: hidden absolute symbol via GOT gets load address added (lea relax or RELATIVE 0x2a)"]
fn pr_32443_hidden_absolute_symbol_through_got_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-fPIC"],
        "lib.c",
        "extern char value[];\nlong lib_func(void) { return (long)value; }\n",
    );
    write(&t, "lib.lds", "PROVIDE_HIDDEN (value = 42);\n");
    write(&t, "m.c", "long lib_func(void);\nint main(void) { return lib_func() == 42 ? 0 : 1; }\n");
    let variants: [(&str, &[&str]); 2] = [("relax", &[]), ("norelax", &["-Wl,--no-relax"])];
    for (name, flags) in variants {
        let lib = t.path(&format!("lib{name}.so"));
        let out = driver(&t, "gcc").arg("-shared").args(flags).arg(&object).arg("lib.lds").arg("-o").arg(&lib).output();
        assert_success(&out.unwrap());
        let exe = t.path(&format!("m{name}"));
        let out = driver(&t, "gcc").arg("m.c").arg(&lib).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let result = run_with_library_path(&exe, t.dir.path());
        assert_eq!(result.status.code(), Some(0), "{name}: {}", readelf_stdout(&["-rW"], &lib));
    }
}
