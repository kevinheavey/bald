//! Batch b09: GNU ld PRs 10326-11168.

use super::*;

/// The value of symbol `name` in `nm` output.
fn b09_nm_value(listing: &str, name: &str) -> u64 {
    let line = listing.lines().find(|l| l.split_whitespace().nth(2) == Some(name)).unwrap_or_else(|| {
        panic!("no {name} in:\n{listing}");
    });
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// Run `exe` under `qemu` with `-L sysroot`, asserting it exits 0 and
/// returning its standard output.
#[track_caller]
fn b09_qemu_stdout(qemu: &str, sysroot: &str, exe: &Path) -> String {
    let ran = qemu_run(qemu, sysroot, exe);
    assert!(ran.status.success(), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

/// `<tool> <args> <file>` (a cross objdump), asserting success; returns stdout.
fn b09_tool(tool: &str, args: &[&str], file: &Path) -> String {
    let out = Command::new(tool).args(args).arg(file).output().unwrap();
    assert!(out.status.success(), "{tool} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// PR ld/10365: a non-PIC ARM shared library whose code calls an external
/// function with an `R_ARM_PC24` branch got neither a PLT entry nor
/// `DT_TEXTREL`, so the loader crashed patching read-only text.
/// Checks the `bl` reaches the other library's function (through the PLT, or
/// with a text relocation flagged by `DT_TEXTREL`) and the program runs.
#[test]
fn pr_10365_arm_pc24_call_from_shared_library_reaches_import() {
    if !have(&["arm-linux-gnueabihf-gcc", "arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let g = cc(&t, "arm-linux-gnueabihf-gcc", &["-fPIC"], "g.c", "int g(void) { return 41; }\n");
    let libg = t.path("libg.so");
    assert_success(&ld(&["-shared"], &[&g], &libg));
    let f = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "f.s",
        "\t.eabi_attribute 28, 1\n\t.syntax unified\n\t.arm\n\t.text\n\t.globl f\n\t.type f, %function\n\
         f:\n\tpush {r4, lr}\n\t.reloc ., R_ARM_PC24, g\n\t.word 0xebfffffe\n\
         \tadd r0, r0, #1\n\tpop {r4, pc}\n",
    );
    assert!(readelf_stdout(&["-r"], &f).contains("R_ARM_PC24"));
    let libf = t.path("libf.so");
    assert_success(&ld(&["-shared"], &[&f, &libg], &libf));
    let dynamic = readelf_stdout(&["-dW"], &libf);
    let relocs = readelf_stdout(&["-rW"], &libf);
    let textrel = dynamic.contains("TEXTREL");
    assert!(
        textrel || relocs.lines().any(|l| l.contains("R_ARM_JUMP_SLOT") && l.contains(" g")),
        "the call to g needs a PLT entry or DT_TEXTREL:\n{dynamic}\n{relocs}"
    );
    if !textrel {
        assert!(!relocs.contains("R_ARM_PC24"), "{relocs}");
    }
    let main = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &[],
        "m.c",
        "#include <stdio.h>\nint f(void);\nint main(void) { printf(\"%d\\n\", f()); return 0; }\n",
    );
    let exe = t.path("m");
    assert_success(&link_with(driver(&t, "arm-linux-gnueabihf-gcc"), &[], &[&main, &libf], &exe));
    let stdout = b09_qemu_stdout("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(stdout.trim(), "42");
}

/// PR ld/10373: SH `--relax` turned a `.uses`-marked `jmp @rN` into `bsr`
/// (a call) instead of `bra`.
/// Checks the relaxed link of the reporter's testcase has no `bsr`.
#[test]
fn pr_10373_sh_relax_never_turns_jmp_into_bsr() {
    if !have(&["sh4-linux-gnu-as", "sh4-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "sh4-linux-gnu-as",
        &["-relax"],
        "jmp.s",
        "\t.globl _start\n_start:\n.L1:\tmov.l\t.L2,r1\n\t.uses\t.L1\n\tjmp\t@r1\n\t nop\n\t.align\t2\n\
         .L2:\t.long\t.L3\n.L3:\tnop\n",
    );
    assert!(readelf_stdout(&["-r"], &object).contains("R_SH_USES"));
    let exe = t.path("jmp");
    assert_success(&ld(&["-m", "shlelf_linux", "--relax"], &[&object], &exe));
    let text = b09_tool("sh4-linux-gnu-objdump", &["-d"], &exe);
    assert!(!text.contains("bsr"), "a jmp must stay a jump, not become a call:\n{text}");
    assert!(text.contains("jmp") || text.contains("bra"), "{text}");
}

/// PR ld/10378: SH `--relax` adjusted `R_SH_SWITCH8` jump-table entries
/// (`.byte L1-L0`) wrongly when code between the labels changed.
/// Checks each table byte equals the final distance between its labels.
#[test]
fn pr_10378_sh_relax_switch8_entries_match_label_distances() {
    if !have(&["sh4-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "sh4-linux-gnu-as",
        &["-relax"],
        "adjsw8.s",
        "L0:\t.byte\tL1-L0\n\t.byte\tL2-L0\n\t.byte\tL3-L0\n\t.align\t1\n\t.globl _start\n_start:\n\
         L1:\tmov.l\t1f,r1\n\t.uses\tL1\n\tjmp\t@r1\n\tnop\n\
         L2:\tmov.l\t1f,r1\n\t.uses\tL2\n\tjmp\t@r1\n\tnop\n\
         L3:\tnop\n\t.align\t2\n1:\t.long\t2f\n2:\n",
    );
    assert!(readelf_stdout(&["-r"], &object).contains("R_SH_SWITCH8"));
    let exe = t.path("adjsw8");
    assert_success(&ld(&["-m", "shlelf_linux", "--relax"], &[&object], &exe));
    let symbols = nm(&[], &exe);
    let labels: Vec<u64> = ["L0", "L1", "L2", "L3"].iter().map(|l| b09_nm_value(&symbols, l)).collect();
    let dump = objdump(&["-s", "-j", ".text"], &exe);
    let row = dump.lines().find(|l| l.trim_start().starts_with(&format!("{:x} ", labels[0]))).unwrap();
    let word = row.split_whitespace().nth(1).unwrap();
    for i in 0..3 {
        let byte = u64::from_str_radix(&word[2 * i..2 * i + 2], 16).unwrap();
        assert_eq!(byte, labels[i + 1] - labels[0], "entry {i}:\n{dump}\n{symbols}");
    }
}

/// PR ld/10429: assignments before an output section that has no input
/// sections (so is not yet allocated, like the kernel's `.data_nosave` with
/// hibernation off) were no longer tied to it, so an orphan could be placed
/// between `. = ALIGN(PAGE_SIZE)` and the section, misaligning it.
/// Checks the empty section's symbols stay page-aligned with the orphan below.
#[test]
fn pr_10429_assignment_before_empty_output_section_stays_with_it() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "k.s",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n\
         .section .data.orphan,\"aw\"\n.globl orphan_sym\norphan_sym: .quad 2\n\
         .section .orph2,\"a\"\n.long 3\n.bss\n.zero 16\n",
    );
    write(
        &t,
        "k.ld",
        "SECTIONS {\n  . = 0x100000;\n  .text : { *(.text) }\n  .data : { *(.data) }\n\
           . = ALIGN(0x1000);\n\
           .data_nosave : { __nosave_begin = .; *(.data.nosave) . = ALIGN(0x1000); __nosave_end = .; }\n\
           .bss : { __bss_start = .; *(.bss) }\n}\n",
    );
    let exe = t.path("k");
    assert_success(&ld(&["-T", t.path("k.ld").to_str().unwrap()], &[&object], &exe));
    let symbols = nm(&[], &exe);
    let begin = b09_nm_value(&symbols, "__nosave_begin");
    assert_eq!(begin % 0x1000, 0, "{symbols}");
    assert_eq!(b09_nm_value(&symbols, "__nosave_end"), begin, "{symbols}");
    assert!(b09_nm_value(&symbols, "orphan_sym") + 8 <= begin, "{symbols}");
    assert!(b09_nm_value(&symbols, "__bss_start") >= begin, "{symbols}");
}

/// PR ld/10433: in a static link, IFUNCs that were defined but never called
/// still got PLT/GOT slots, which shifted the slots of the called ones, so
/// `stpcpy` ran `__stpncpy_ssse3`.
/// Checks a static (and static-pie) program with unused IFUNCs between used
/// ones calls each used IFUNC's own implementation.
#[test]
fn pr_10433_static_unused_ifuncs_do_not_shift_used_ones() {
    if !elf_x86_64_host() || !have(&["gcc"]) || !glibc_static_available() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2"],
        "if.c",
        "#define IF(n, v) static int n##_impl(void) { return v; } \\\n\
           static void *n##_resolve(void) { return (void *) n##_impl; } \\\n\
           int n(void) __attribute__((ifunc(#n \"_resolve\")));\n\
         IF(unused1, 1) IF(used1, 10) IF(unused2, 2) IF(used2, 20) IF(unused3, 3) IF(used3, 30)\n\
         int (*ptr)(void) = used3;\n\
         int main(void) { return used1() + 2 * used2() + ptr() == 10 + 40 + 30 ? 0 : 1; }\n",
    );
    for mode in ["-static", "-static-pie"] {
        let exe = t.path(&format!("if{mode}"));
        assert_success(&link_with(driver(&t, "gcc"), &[mode], &[&object], &exe));
        assert_eq!(run(&exe).status.code(), Some(0), "{mode}");
    }
}

/// PR ld/10518: with `TEST_1.0.1 { *new*; }; TEST_1.0 { global: *; };`, the
/// catch-all `*` took `test_new` away from the more specific `*new*`.
/// Checks `test_new` gets `TEST_1.0.1` and `test` gets `TEST_1.0`.
#[test]
fn pr_10518_version_script_global_star_is_the_fallback() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object =
        cc(&t, "gcc", &["-fPIC"], "test.c", "int test(void) { return 1; }\nint test_new(void) { return 2; }\n");
    write(&t, "test.version", "TEST_1.0.1 {\n  *new*;\n};\n\nTEST_1.0 {\n  global: *;\n};\n");
    let lib = t.path("test.so");
    assert_success(&ld(&["-shared", "-version-script", t.path("test.version").to_str().unwrap()], &[&object], &lib));
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym.lines().any(|l| l.ends_with(" test_new@@TEST_1.0.1")), "{dynsym}");
    assert!(dynsym.lines().any(|l| l.ends_with(" test@@TEST_1.0")), "{dynsym}");
}

/// PR ld/10576: with `--pic-veneer`, ARM ld converted ARM-state veneers to
/// PIC form but emitted no veneer at all for Thumb callers of far ARM code.
/// Checks a Thumb call to ARM code 32 MiB away gets a working veneer that
/// holds no absolute address of the target.
#[test]
fn pr_10576_pic_veneer_from_thumb_to_far_arm_code() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objdump", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &["-march=armv7-a"],
        "tv.s",
        "\t.syntax unified\n\t.thumb\n\t.text\n\t.globl _start\n\t.type _start, %function\n\t.thumb_func\n\
         _start:\n\tmovs r0, #5\n\tbl far_arm\n\tmovs r7, #1\n\tsvc 0\n\
         \t.section .far, \"ax\"\n\t.arm\n\t.globl far_arm\n\t.type far_arm, %function\n\
         far_arm:\n\tadd r0, r0, #37\n\tbx lr\n",
    );
    write(
        &t,
        "tv.ld",
        "ENTRY(_start)\nSECTIONS {\n  . = 0x10000;\n  .text : { *(.text) }\n  .far 0x2000000 : { *(.far) }\n}\n",
    );
    let exe = t.path("tv");
    assert_success(&ld(&["-T", t.path("tv.ld").to_str().unwrap(), "--pic-veneer"], &[&object], &exe));
    let ran = Command::new("qemu-arm-static").arg(&exe).output().unwrap();
    assert_eq!(ran.status.code(), Some(42), "{ran:?}");
    let text = objdump(&["-s", "-j", ".text"], &exe);
    assert!(!text.contains("00000002"), "a PIC veneer must not hold far_arm's address 0x2000000:\n{text}");
}

/// PR ld/11012: with `-z nocombreloc`, a ppc64 shared library's IRELATIVE
/// relocations could be processed before the relative relocations of the
/// `.opd` descriptors their resolvers need, so the loader called garbage.
/// Checks every `R_PPC64_RELATIVE` precedes the first IRELATIVE/JMP_IREL and
/// the library's IFUNCs work at run time.
#[test]
fn pr_11012_ppc64_relative_relocs_precede_irelative_with_nocombreloc() {
    if !have(&["powerpc64-linux-gnu-gcc", "qemu-ppc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "powerpc64-linux-gnu-gcc",
        &["-O2", "-fPIC"],
        "il.c",
        "static int impl_a(void) { return 40; }\nstatic int impl_b(void) { return 2; }\n\
         static void *res_a(void) { return (void *) impl_a; }\n\
         static void *res_b(void) { return (void *) impl_b; }\n\
         __attribute__((visibility(\"hidden\"))) int fa(void) __attribute__((ifunc(\"res_a\")));\n\
         __attribute__((visibility(\"hidden\"))) int fb(void) __attribute__((ifunc(\"res_b\")));\n\
         int (*pa)(void) = fa;\nint sum(void) { return fa() + fb() + pa() - 40; }\n",
    );
    let lib = t.path("libil.so");
    assert_success(&link_with(
        driver(&t, "powerpc64-linux-gnu-gcc"),
        &["-shared", "-Wl,-z,nocombreloc"],
        &[&object],
        &lib,
    ));
    let relocs = readelf_stdout(&["-rW"], &lib);
    let kinds: Vec<&str> = relocs.lines().filter_map(|l| l.split_whitespace().nth(2)).collect();
    let first_irel = kinds.iter().position(|k| *k == "R_PPC64_IRELATIVE" || *k == "R_PPC64_JMP_IREL");
    let first_irel = first_irel.unwrap_or_else(|| panic!("no IFUNC relocation:\n{relocs}"));
    let last_relative = kinds.iter().rposition(|k| *k == "R_PPC64_RELATIVE").unwrap();
    assert!(last_relative < first_irel, "{relocs}");
    let main = cc(
        &t,
        "powerpc64-linux-gnu-gcc",
        &[],
        "im.c",
        "#include <stdio.h>\nint sum(void);\nint main(void) { printf(\"%d\\n\", sum()); return 0; }\n",
    );
    let exe = t.path("im");
    assert_success(&link_with(driver(&t, "powerpc64-linux-gnu-gcc"), &[], &[&main, &lib], &exe));
    assert_eq!(b09_qemu_stdout("qemu-ppc64-static", "/usr/powerpc64-linux-gnu", &exe).trim(), "42");
}

/// PR ld/11047: when ppc64 ld optimized a `-fPIC` general-dynamic TLS call
/// away in a static link, the leftover relocation still referenced
/// `__tls_get_addr`, giving "undefined reference to `__tls_get_addr'".
/// Checks a static link without any `__tls_get_addr` succeeds, and a static
/// glibc program reads the variables correctly (big- and little-endian).
#[test]
fn pr_11047_ppc64_static_tls_needs_no_tls_get_addr() {
    for (triple, qemu) in
        [("powerpc64-linux-gnu", "qemu-ppc64-static"), ("powerpc64le-linux-gnu", "qemu-ppc64le-static")]
    {
        let gcc = format!("{triple}-gcc");
        let assembler = format!("{triple}-as");
        if !have(&[gcc.as_str(), assembler.as_str(), qemu]) {
            continue;
        }
        let t = TestDir::new();
        let tls = cc(
            &t,
            &gcc,
            &["-O2", "-fPIC"],
            "tg.c",
            "__thread int x = 5;\nstatic __thread int y = 7;\nint get(void) { return x + y; }\n",
        );
        assert!(readelf_stdout(&["-rW"], &tls).contains("__tls_get_addr"), "{triple}");
        let start = gas(&t, &assembler, &[], "st.s", ".globl _start\n_start:\n bl get\n nop\n");
        assert_success(&ld(&["-static"], &[&start, &tls], &t.path("bare")));
        if !Path::new(&format!("/usr/{triple}/lib/libc.a")).exists() {
            eprintln!("skipping: no static glibc for {triple}");
            continue;
        }
        let main = cc(
            &t,
            &gcc,
            &[],
            "tm.c",
            "#include <stdio.h>\nint get(void);\nint main(void) { printf(\"%d\\n\", get()); return 0; }\n",
        );
        let exe = t.path("tm");
        assert_success(&link_with(driver(&t, &gcc), &["-static"], &[&main, &tls], &exe));
        assert_eq!(b09_qemu_stdout(qemu, &format!("/usr/{triple}"), &exe).trim(), "12", "{triple}");
    }
}

/// PR ld/11088: ppc64 `-shared --gc-sections` hit an internal error in
/// `ppc64_elf_gc_sweep_hook` when a collected section called a hidden
/// function, whose PLT entry had already been dropped when it was made local.
/// Checks the link succeeds (ELFv1 and ELFv2) and the library still works.
#[test]
fn pr_11088_ppc64_gc_sections_collects_call_to_hidden_function() {
    for (triple, qemu) in
        [("powerpc64-linux-gnu", "qemu-ppc64-static"), ("powerpc64le-linux-gnu", "qemu-ppc64le-static")]
    {
        let gcc = format!("{triple}-gcc");
        if !have(&[gcc.as_str(), qemu]) {
            continue;
        }
        let t = TestDir::new();
        let flags = ["-O2", "-fPIC", "-ffunction-sections"];
        let a = cc(
            &t,
            &gcc,
            &flags,
            "ga.c",
            "__attribute__((visibility(\"hidden\"))) int helper(int);\n\
             int live(int x) { return helper(x) + 1; }\n\
             __attribute__((visibility(\"hidden\"))) int dead(int x) { return helper(x) * 2; }\n",
        );
        let b = cc(
            &t,
            &gcc,
            &flags,
            "gb.c",
            "__attribute__((visibility(\"hidden\"))) int helper(int x) { return x + 41; }\n",
        );
        let lib = t.path("libgc.so");
        let out = ld(&["-shared", "--gc-sections", "--print-gc-sections"], &[&a, &b], &lib);
        let stderr = assert_success(&out);
        assert!(stderr.contains(".text.dead"), "{triple}: {stderr}");
        let main = cc(
            &t,
            &gcc,
            &[],
            "gm.c",
            "#include <stdio.h>\nint live(int);\nint main(void) { printf(\"%d\\n\", live(0)); return 0; }\n",
        );
        let exe = t.path("gm");
        assert_success(&link_with(driver(&t, &gcc), &[], &[&main, &lib], &exe));
        assert_eq!(b09_qemu_stdout(qemu, &format!("/usr/{triple}"), &exe).trim(), "42", "{triple}");
    }
}

/// PR ld/10957: relocation errors named only the source line (or nothing
/// precise), not the section and offset of the failing relocation, which
/// is what is needed to find it with objdump.
/// Checks a relocation overflow and an undefined reference both report
/// `(.text+0x...)`.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 10957): relocation overflow error lacks (section+offset) location"]
fn pr_10957_relocation_errors_report_section_and_offset() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "tr.s",
        "\t.text\n\t.globl _start\n_start:\n\tnop\n\tmovl $big, %eax\n\tcall undefined_fn\n\tret\n",
    );
    let stderr = rejected(&ld(&["--defsym", "big=0x123456789"], &[&object], &t.path("tr")));
    assert!(stderr.contains("undefined_fn"), "{stderr}");
    assert!(stderr.contains("(.text+0x7)"), "the undefined reference needs its section+offset:\n{stderr}");
    let stderr =
        rejected(&ld(&["--defsym", "big=0x123456789", "--defsym", "undefined_fn=_start"], &[&object], &t.path("tr")));
    assert!(stderr.contains("big"), "{stderr}");
    assert!(stderr.contains("(.text+0x2)"), "the overflowing relocation needs its section+offset:\n{stderr}");
}

/// PR ld/10426: an undefined reference to a function that is an IFUNC (in a
/// shared library, or typed `gnu_indirect_function` in the referencing
/// object) was written as an `STT_GNU_IFUNC` `SHN_UNDEF` symbol; IFUNC is a
/// property of a definition only.
/// Checks executables and a shared library have no undefined IFUNC symbol.
#[test]
#[ignore = "Deliberate choice (GNU ld PR 10426): -shared keeps an undefined symbol typed IFUNC (GNU writes FUNC; LLD keeps IFUNC too)"]
fn pr_10426_undefined_symbols_are_never_ifunc() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let lib = cc(
        &t,
        "gcc",
        &["-O2", "-fPIC"],
        "lib.c",
        "static int one(void) { return 1; }\nstatic void *resolve(void) { return (void *) one; }\n\
         int library_func2(void) __attribute__((ifunc(\"resolve\")));\n",
    );
    let libso = t.path("libshared_ifunc.so");
    assert_success(&ld(&["-shared"], &[&lib], &libso));
    let undefined_ifunc = |image: &Path| {
        let syms = readelf_stdout(&["-Ws"], image);
        syms.lines().filter(|l| l.contains("IFUNC") && l.contains(" UND ")).map(str::to_string).collect::<Vec<_>>()
    };
    let call = cc(
        &t,
        "gcc",
        &["-O2"],
        "test1.c",
        "extern int library_func2 (void);\nint main (void) { return library_func2 () == 1 ? 0 : 1; }\n",
    );
    let pointer = cc(
        &t,
        "gcc",
        &["-O2"],
        "test2.c",
        "extern int library_func2 (void);\nint (*fn) (void) = library_func2;\n\
         int main (void) { return fn () == 1 ? 0 : 1; }\n",
    );
    for (name, object) in [("test1", &call), ("test2", &pointer)] {
        let exe = t.path(name);
        assert_success(&link_with(driver(&t, "gcc"), &["-no-pie"], &[object.as_path(), &libso], &exe));
        assert_eq!(run_with_library_path(&exe, t.dir.path()).status.code(), Some(0), "{name}");
        assert_eq!(undefined_ifunc(&exe), Vec::<String>::new(), "{name}");
    }
    // ld-ifunc/test-2.c: the object itself types the undefined symbol IFUNC.
    let typed = cc(
        &t,
        "gcc",
        &["-fPIC"],
        "test-2.c",
        "extern int library_func2 (void);\nint foo (void) { library_func2 (); return 0; }\n\
         __asm__(\".type library_func2, %gnu_indirect_function\");\n",
    );
    assert!(readelf_stdout(&["-Ws"], &typed).lines().any(|l| l.contains("IFUNC") && l.contains(" UND ")));
    for (name, args) in [("libtest-2.so", &["-shared"][..]), ("libtest-2-now.so", &["-shared", "-z", "now"][..])] {
        let out = t.path(name);
        assert_success(&ld(args, &[&typed], &out));
        assert_eq!(undefined_ifunc(&out), Vec::<String>::new(), "{name}");
    }
}
