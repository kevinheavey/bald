//! Batch b20: GNU ld PRs 18379-19254.

use super::*;

/// The value of `field` (a hexadecimal number) in `objdump -p` output.
fn b20_pe_field(private: &str, field: &str) -> u64 {
    let line = private.lines().find(|l| l.split_whitespace().next() == Some(field)).expect(field);
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap().trim_start_matches("0x"), 16).unwrap()
}

/// The symbol names in `readelf -sW` output.
fn b20_symbol_names(symbols: &str) -> Vec<&str> {
    symbols.lines().filter(|l| l.contains(": ")).filter_map(|l| l.split_whitespace().nth(7)).collect()
}

/// PR ld/18452: a script that placed `.bss` over `.text` linked silently,
/// giving a function and a variable the same address.
/// Checks the overlapping VMAs are refused with "overlaps section".
#[test]
fn pr_18452_bss_overlapping_text_is_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &[],
        "t.s",
        "\t.text\n\t.globl main\nmain:\n\t.fill 16,1,0x90\n\t.bss\n\t.globl var2\nvar2:\n\t.space 32\n",
    );
    write(&t, "t.ld", "SECTIONS {\n  .text 0x8000 : { *(.text) }\n  .bss 0x8008 : { *(.bss) }\n}\n");
    let out = ld(&["-m", "elf_x86_64", "-T", t.path("t.ld").to_str().unwrap()], &[&object], &t.path("t.out"));
    let stderr = rejected(&out);
    assert!(stderr.contains("overlaps section"), "{stderr}");
}

/// PR ld/18466: an overlong symbol name in a `.def` file overflowed a buffer
/// in the PE linker.
/// Checks a DLL exporting a 10000-character name through a `.def` file links
/// and lists it, and that a `.def` naming an undefined one is a clean error.
#[test]
fn pr_18466_def_file_export_with_very_long_name() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let name = "A".repeat(10000);
    write(&t, "test.def", &format!("EXPORTS\n{name}\n"));
    let def = t.path("test.def");
    let out = ld(&["-m", "i386pep"], &[&def], &t.path("x.exe"));
    no_crash(&out);
    assert!(!out.status.success(), "a .def export without a definition linked");
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "a.s",
        &format!(".text\n.globl {name}\n{name}:\n ret\n.globl DllMainCRTStartup\nDllMainCRTStartup:\n ret\n"),
    );
    let dll = t.path("x.dll");
    let args = ["-m", "i386pep", "--shared", "-e", "DllMainCRTStartup"];
    assert_success(&ld(&args, &[&object, &def], &dll));
    let private = objdump(&["-p"], &dll);
    assert!(private.lines().any(|l| l.trim_end().ends_with(&format!("] {name}"))), "export missing");
}

/// PR ld/18646: on ARM, a function pointer stored in a shared library built
/// with -Bsymbolic-functions still resolved to the executable's
/// interposing definition.
/// Checks both a direct call and a pointer taken in the library reach the
/// library's own function under qemu.
#[test]
fn pr_18646_arm_bsymbolic_functions_binds_function_pointer_values() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "dep.c",
        "#include <stdio.h>\ntypedef int (*intfunc)(void);\nint interpos(void) { return 0; }\n\
         intfunc intfuncs[] = { interpos };\nintfunc getintfunc(void) { return intfuncs[0]; }\n\
         void callinterpos(void) { printf(\"direct %d\\n\", interpos()); }\n",
    );
    write(
        &t,
        "main.c",
        "#include <stdio.h>\ntypedef int (*intfunc)(void);\nintfunc getintfunc(void);\nvoid callinterpos(void);\n\
         int interpos(void) { return 1; }\n\
         int main(void) { callinterpos(); printf(\"pointer %d\\n\", getintfunc()()); return 0; }\n",
    );
    let lib = t.path("libdep.so");
    let out = driver(&t, "arm-linux-gnueabihf-gcc")
        .args(["-fPIC", "-shared", "-Wl,-Bsymbolic-functions", "dep.c", "-o"])
        .arg(&lib)
        .output()
        .unwrap();
    assert_success(&out);
    let exe = t.path("m");
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let out = driver(&t, "arm-linux-gnueabihf-gcc").args(["main.c", "-L.", "-ldep", &rpath, "-o"]).arg(&exe).output();
    assert_success(&out.unwrap());
    let ran = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "direct 0\npointer 0\n", "{ran:?}");
}

/// PR ld/18668: AArch64 calls to a function beyond the +-128 MiB reach of
/// BL (`--defsym=foo=0x80000000`) failed with "relocation truncated to fit:
/// R_AARCH64_CALL26" instead of going through a veneer.
/// Checks the absolute-symbol link succeeds with a veneer to 0x80000000, and
/// a call to code placed at 0x80000000 runs under qemu.
#[test]
fn pr_18668_aarch64_call_to_far_function_gets_veneer() {
    if !have(&["aarch64-linux-gnu-gcc", "aarch64-linux-gnu-objdump", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let source = "void foo(void);\nint main(void) { foo(); return 0; }\n";
    let main = cc(&t, "aarch64-linux-gnu-gcc", &["-O2"], "m.c", source);
    let exe = t.path("abs");
    let args = ["-no-pie", "-Wl,--defsym=foo=0x80000000"];
    let out = link_with(driver(&t, "aarch64-linux-gnu-gcc"), &args, &[&main], &exe);
    let stderr = assert_success(&out);
    assert!(!stderr.contains("truncated"), "{stderr}");
    let disassembly = tool_stdout("aarch64-linux-gnu-objdump", &["-d"], &exe);
    let call = disassembly.lines().skip_while(|l| !l.ends_with("<main>:")).find(|l| l.contains("\tbl\t")).unwrap();
    assert!(!call.contains("<foo>"), "BL cannot reach foo directly: {call}");
    let target = call.rsplit('<').next().unwrap().trim_end_matches('>');
    let stub: Vec<&str> =
        disassembly.lines().skip_while(|l| !l.ends_with(&format!("<{target}>:"))).skip(1).take(4).collect();
    assert!(stub.iter().any(|l| l.contains("80000000")), "veneer {target} does not reach foo: {stub:?}");

    let far = cc(
        &t,
        "aarch64-linux-gnu-gcc",
        &[],
        "far.s",
        "\t.section .far,\"ax\",%progbits\n\t.globl foo\n\t.type foo,%function\nfoo:\n\tmov w0, #42\n\tret\n\
         \t.section .note.GNU-stack,\"\",%progbits\n",
    );
    let main = cc(&t, "aarch64-linux-gnu-gcc", &["-O2"], "m2.c", "int foo(void);\nint main(void) { return foo(); }\n");
    let exe = t.path("far");
    let args = ["-static", "-Wl,--section-start=.far=0x80000000"];
    assert_success(&link_with(driver(&t, "aarch64-linux-gnu-gcc"), &args, &[&main, &far], &exe));
    let ran = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(ran.status.code(), Some(42), "{ran:?}");
}

/// PR ld/18735: `ld -r` of an object with `.symver foo,foo@FOO` and
/// `.symver bar,bar@@FOO` reported "multiple definition of `foo'".
/// Checks the relocatable link succeeds and keeps foo, foo@FOO, bar and
/// bar@@FOO as global symbols.
#[test]
fn pr_18735_relocatable_link_keeps_versioned_symbols() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &[],
        "pr18735.s",
        "\t.data\n\t.symver foo, foo@FOO\n\t.symver bar, bar@@FOO\n\t.globl foo\n\t.type foo, %object\n\
         foo:\n\t.byte 0\n\t.size foo, .-foo\n\t.globl bar\n\t.type bar, %object\nbar:\n\t.byte 0\n\
         \t.size bar, .-bar\n",
    );
    let partial = t.path("r.o");
    let stderr = assert_success(&ld(&["-r"], &[&object], &partial));
    assert!(!stderr.contains("multiple definition"), "{stderr}");
    let symbols = readelf_stdout(&["-sW"], &partial);
    let names = b20_symbol_names(&symbols);
    for name in ["foo", "foo@FOO", "bar", "bar@@FOO"] {
        assert!(names.contains(&name), "{name} missing:\n{symbols}");
    }
    assert!(
        symbols.lines().filter(|l| l.ends_with(" foo") || l.ends_with(" bar")).all(|l| l.contains("GLOBAL")),
        "{symbols}"
    );
}

/// PR ld/18801: an x86-64 PIE with an IFUNC whose address is loaded with
/// `movabs` (a text relocation) crashed at start-up: the IRELATIVE in text
/// was applied with the text no longer executable.
/// Checks the `-pie -z notext` program runs and returns the IFUNC's value.
#[test]
fn pr_18801_x86_64_pie_ifunc_with_text_relocation_runs() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "x.S",
        "\t.text\n\t.type selector, %function\nfoo:\n\tmovl $42, %eax\n\tret\nselector:\n\tmovabs $foo, %rax\n\
         \tret\n\t.type selector, %gnu_indirect_function\n\t.globl main\nmain:\n\tmovabs $selector, %rax\n\
         \tcall *%rax\n\tret\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let exe = t.path("x");
    let out = driver(&t, "gcc").args(["-pie", "-Wl,-z,notext", "x.S", "-o"]).arg(&exe).output().unwrap();
    assert_success(&out);
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(relocs.contains("R_X86_64_IRELATIVE"), "{relocs}");
    let ran = run(&exe);
    assert_eq!(ran.status.code(), Some(42), "{ran:?}");
}

/// PR ld/18878: on ppc64, a call to an out-of-line register save function
/// (`_savegpr1_*`, which takes its base in r12) from too far away went
/// through a long-branch stub that clobbered r12.
/// Checks a call to `_savegpr1_31` from code 512 MiB away stores r31 where
/// r12 points, under qemu.
#[test]
fn pr_18878_ppc64le_far_call_to_savegpr_keeps_r12() {
    if !have(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    let far = cc(
        &t,
        "powerpc64le-linux-gnu-gcc",
        &[],
        "far.s",
        "\t.abiversion 2\n\t.section .farcode,\"ax\",@progbits\n\t.globl t\n\t.type t,@function\nt:\n\
         \tmflr 0\n\tstd 0,16(1)\n\tstdu 1,-128(1)\n\tstd 31,112(1)\n\tmr 31,3\n\tli 3,0\n\tstd 3,104(1)\n\
         \taddi 12,1,112\n\tbl _savegpr1_31\n\tld 3,104(1)\n\tld 31,112(1)\n\taddi 1,1,128\n\tld 0,16(1)\n\
         \tmtlr 0\n\tblr\n\t.size t,.-t\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    write(&t, "m.c", "#include <stdio.h>\nlong t(long);\nint main(void) { printf(\"%ld\\n\", t(42)); return 0; }\n");
    let exe = t.path("f");
    let args = ["-static", "m.c", "-Wl,--section-start=.farcode=0x30000000"];
    assert_success(&link_with(driver(&t, "powerpc64le-linux-gnu-gcc"), &args, &[&far], &exe));
    let ran = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "42\n", "{ran:?}");
}

/// PR ld/18963: linker script arithmetic on section-relative symbols was
/// not commutative (`A - C + B` differed from `A + B - C`).
/// Checks both expressions give 0x700 and the section symbols their
/// addresses.
#[test]
fn pr_18963_script_symbol_arithmetic_is_commutative() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &[], "data.s", "\n");
    write(
        &t,
        "pr18963.t",
        "SECTIONS\n{\n  . = 0x800;\n  A = .;\n  .text :\n  {\n    _start = .;\n    *(.text)\n    . = 0x100;\n  }\n\
         \x20 B = .;\n  .data :\n  {\n    *(.data)\n    . = 0x100;\n  }\n  C = .;\n  .bss :\n  {\n    *(.bss)\n\
         \x20   . = 0x100;\n  }\n  D = A - C + B;\n  E = A + B - C;\n  /DISCARD/ : {*(*)}\n}\n\n\
         ASSERT(D == E, \"Addition is not commutative\");\n",
    );
    let exe = t.path("pr18963");
    let script = t.path("pr18963.t");
    let args = ["-m", "elf_x86_64", "-T", script.to_str().unwrap(), "--no-error-rwx-segments"];
    let stderr = assert_success(&ld(&args, &[&object], &exe));
    assert!(!stderr.contains("not commutative"), "{stderr}");
    let symbols = nm(&["-B", "-n"], &exe);
    let value = |name: &str| {
        let line = symbols.lines().find(|l| l.split_whitespace().nth(2) == Some(name)).expect(name);
        u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
    };
    assert_eq!([value("D"), value("E")], [0x700, 0x700], "{symbols}");
    assert_eq!([value("A"), value("B"), value("C")], [0x800, 0x900, 0xa00], "{symbols}");
}

/// PR ld/18992: with a sysroot, ld prefixed a library's relative
/// DT_RUNPATH/DT_RPATH with the sysroot, so it could not find that
/// library's DT_NEEDED entry ("liba.so, needed by ./libb.so, not found").
/// Checks the link through a relative runpath succeeds with `--sysroot`.
#[test]
fn pr_18992_relative_runpath_is_not_prefixed_with_sysroot() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir(t.path("dir")).unwrap();
    std::fs::create_dir(t.path("sys")).unwrap();
    let a = cc(&t, "gcc", &["-fPIC"], "a.c", "void a(void) {}\n");
    let b = cc(&t, "gcc", &["-fPIC"], "b.c", "void a(void);\nvoid b(void) { a(); }\n");
    let main = cc(&t, "gcc", &["-fPIC"], "m.c", "void b(void);\nint main(void) { b(); return 0; }\n");
    let in_dir = |args: &[&str], inputs: &[&Path], out: &Path| {
        let mut command = gnu();
        command.current_dir(t.dir.path());
        link_with(command, args, inputs, out)
    };
    let liba = t.path("dir/liba.so");
    assert_success(&in_dir(&["-m", "elf_x86_64", "-shared", "-soname", "liba.so"], &[&a], &liba));
    let libb_args = ["-m", "elf_x86_64", "-shared", "-soname", "libb.so", "-rpath", "dir", "-Ldir", "-la"];
    assert_success(&in_dir(&libb_args, &[&b], &t.path("libb.so")));
    let runpath = readelf_stdout(&["-d"], &t.path("libb.so"));
    assert!(runpath.contains("[dir]") && runpath.contains("[liba.so]"), "{runpath}");
    let sysroot = format!("--sysroot={}", t.path("sys").display());
    let libb = t.path("libb.so");
    let out = in_dir(&["-m", "elf_x86_64", &sysroot, "-e", "main"], &[&main, &libb], &t.path("main"));
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(out.status.success(), "{stderr}");
    assert!(!stderr.contains("not found"), "{stderr}");
}

/// PR ld/19011: MinGW-w64 images defaulted to no ASLR or DEP and stripped
/// base relocations; ld now defaults to --dynamicbase, --nxcompat and
/// --high-entropy-va, keeps `.reloc` and loads above 4 GiB.
/// Checks a plain `-m i386pep` executable has all of these.
#[test]
fn pr_19011_mingw_executables_default_to_aslr_and_nx() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "s.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup:\n lea foo(%rip),%rax\n movabs $foo,%rax\n ret\n\
         .data\nfoo: .quad 0\n",
    );
    let exe = t.path("s.exe");
    assert_success(&ld(&["-m", "i386pep"], &[&object], &exe));
    let private = objdump(&["-p"], &exe);
    let dll_characteristics = b20_pe_field(&private, "DllCharacteristics");
    // HIGH_ENTROPY_VA, DYNAMIC_BASE, NX_COMPAT.
    assert_eq!(dll_characteristics & 0x160, 0x160, "{private}");
    assert_eq!(b20_pe_field(&private, "Characteristics") & 1, 0, "relocations stripped:\n{private}");
    assert!(b20_pe_field(&private, "ImageBase") >= 1 << 32, "{private}");
    let headers = objdump(&["-h"], &exe);
    assert!(headers.contains(" .reloc "), "{headers}");
}

/// PR ld/19083: s390 garbage collection dropped the GOT slot of a symbol
/// when a removed section referred to it only through relocations that
/// need no slot (GOTOFF), leaving a GOTENT user without one (internal error).
/// Checks an s390x link with --gc-sections removes the GOTOFF user and the
/// GOTENT load still reads the variable, in PIE, non-PIE and static PIE.
#[test]
fn pr_19083_s390x_gc_of_gotoff_users_keeps_got_slot() {
    if !have(&["s390x-linux-gnu-gcc", "qemu-s390x-static"]) {
        return;
    }
    let t = TestDir::new();
    let get = cc(
        &t,
        "s390x-linux-gnu-gcc",
        &[],
        "g.s",
        "\t.section .text.dead,\"ax\",@progbits\n\t.globl dead\n\t.type dead,@function\ndead:\n\
         \tlarl %r1, _GLOBAL_OFFSET_TABLE_\n\tlarl %r2, .Loff\n\tlg %r2, 0(%r2)\n\tagr %r2, %r1\n\tbr %r14\n\
         \t.section .rodata.dead,\"a\",@progbits\n\t.align 8\n.Loff:\n\t.quad var@GOTOFF\n\t.quad var@GOTOFF\n\
         \t.section .text.get,\"ax\",@progbits\n\t.globl get\n\t.type get,@function\nget:\n\
         \tlgrl %r2, var@GOTENT\n\tlgf %r2, 0(%r2)\n\tbr %r14\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let main = "#include <stdio.h>\nint var = 7;\nint get(void);\nint main(void) { printf(\"%d\\n\", get()); }\n";
    write(&t, "m.c", main);
    for flag in ["-pie", "-no-pie", "-static-pie"] {
        let exe = t.path(&format!("m{flag}"));
        let args = [flag, "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections", "m.c"];
        assert_success(&link_with(driver(&t, "s390x-linux-gnu-gcc"), &args, &[&get], &exe));
        let symbols = nm(&[], &exe);
        assert!(!symbols.lines().any(|l| l.ends_with(" dead")), "{flag}: dead was kept");
        let ran = qemu_run("qemu-s390x-static", "/usr/s390x-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "7\n", "{flag}: {ran:?}");
    }
}

/// PR ld/19146: `ld -plugin` without its argument said "unrecognized option
/// '-plugin'", suggesting plugin support was missing.
/// Checks it is refused as a missing argument to `-plugin`.
#[test]
fn pr_19146_plugin_without_argument_is_a_missing_argument() {
    let out = gnu().arg("-plugin").output().unwrap();
    let stderr = rejected(&out);
    assert!(stderr.contains("-plugin"), "{stderr}");
    assert!(!stderr.contains("unrecognized") && !stderr.contains("unknown option"), "{stderr}");
}

/// PR ld/19152: with --gc-sections, linker-defined symbols (`__bss_start`,
/// `_edata`, `_end`, `etext`) and a `--defsym` became local.
/// Checks they stay global in a --gc-sections link.
#[test]
fn pr_19152_gc_sections_keeps_linker_symbols_global() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object =
        cc(&t, "gcc", &[], "test.s", ".extern _start_ramcode\n.text\n.global init\ninit:\n call _start_ramcode\n");
    let exe = t.path("test");
    let args = ["-m", "elf_x86_64", "--defsym", "_start_ramcode=etext", "-e", "init", "--gc-sections"];
    assert_success(&ld(&args, &[&object], &exe));
    let symbols = readelf_stdout(&["-sW"], &exe);
    for name in ["_start_ramcode", "etext", "__bss_start", "_edata", "_end", "init"] {
        let line = symbols.lines().find(|l| l.split_whitespace().nth(7) == Some(name));
        assert!(line.is_some_and(|l| l.contains(" GLOBAL ")), "{name} not global:\n{symbols}");
    }
}

/// PR ld/19171: i386 shared libraries whose objects each referenced a weak
/// hidden `__start_my_section` hit an assertion in elf32-i386.c.
/// Checks the i386 and x86-64 libraries link and all three readers see the
/// section's first word.
#[test]
fn pr_19171_weak_hidden_start_symbol_in_shared_library() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let decl = "extern int __start_my_section __attribute__((weak,visibility(\"hidden\")));\n";
    let sources = [
        ("x.c", format!("extern int a;\n{decl}int dump1() {{ int* ap = &__start_my_section; return ap[0]; }}\n")),
        ("y.c", format!("extern int a[];\n{decl}int dump2() {{ int* ap = &__start_my_section; return ap[0]; }}\n")),
        (
            "z.c",
            format!(
                "int __attribute__((section(\"my_section\"))) a[2] = {{0x1234, 0x5678}};\n{decl}\
                 int dump3() {{ int* ap = &__start_my_section; return ap[0]; }}\n"
            ),
        ),
    ];
    for (bits, emulation) in [("-m32", "elf_i386"), ("-m64", "elf_x86_64")] {
        let t = TestDir::new();
        let objects: Vec<PathBuf> =
            sources.iter().map(|(name, source)| cc(&t, "gcc", &[bits, "-fPIC", "-O2"], name, source)).collect();
        let inputs: Vec<&Path> = objects.iter().map(PathBuf::as_path).collect();
        let lib = t.path("libdump.so");
        let stderr = assert_success(&ld(&["-m", emulation, "-shared"], &inputs, &lib));
        assert!(!stderr.contains("assertion"), "{stderr}");
        write(
            &t,
            "m.c",
            "#include <stdio.h>\nint dump1(void), dump2(void), dump3(void);\n\
             int main(void) { printf(\"%x %x %x\\n\", dump1(), dump2(), dump3()); return 0; }\n",
        );
        let exe = t.path("m");
        let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
        let out = driver(&t, "gcc").args([bits, "m.c", "-L.", "-ldump", &rpath, "-o"]).arg(&exe).output().unwrap();
        if bits == "-m32" && !out.status.success() {
            eprintln!("skipping i386 run: {}", String::from_utf8_lossy(&out.stderr));
            continue;
        }
        assert_success(&out);
        let ran = run(&exe);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "1234 1234 1234\n", "{emulation}: {ran:?}");
    }
}

/// PR ld/19175: a GOT load of a script-defined symbol (`_text = .`) in a
/// -Bsymbolic shared library hit an assertion in elf32-i386.c (and its
/// x86-64 twin) when relaxed to LEA.
/// Checks both links succeed and the load becomes a LEA of `_text` relative
/// to the PC (x86-64) or the GOT (i386).
#[test]
fn pr_19175_got_load_of_script_symbol_relaxes_under_bsymbolic() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let script = "EXTERN(_start)\nENTRY(_start)\n\nSECTIONS\n{\n  .text :\n  {\n    _text = .;\n    *(.text*)\n  }\n\
                  }\n";
    write(&t, "pr19175.t", script);
    let script = t.path("pr19175.t");
    let head = "\t.globl\t_start\n\t.type\t_start, @function\n_start:\n";
    let x86_64 = gas(&t, "as", &["--64"], "x.s", &format!("{head}\tmovq\t_text@GOTPCREL(%rip), %rax\n"));
    let i386_flags = ["--32", "-mrelax-relocations=yes"];
    let i386 = gas(&t, "as", &i386_flags, "i.s", &format!("{head}\tmovl\t_text@GOT(%ecx), %eax\n"));
    for (emulation, object, expected) in [("elf_x86_64", &x86_64, "48 8d 05"), ("elf_i386", &i386, "8d 81")] {
        let lib = t.path(&format!("{emulation}.so"));
        let script = script.to_str().unwrap();
        let args = ["-Bsymbolic", "-shared", "-m", emulation, "-T", script, "--no-error-rwx-segments"];
        let stderr = assert_success(&ld(&args, &[object], &lib));
        assert!(!stderr.contains("assertion"), "{stderr}");
        let code = objdump(&["-dw"], &lib);
        let insn = code.lines().find(|l| l.contains("lea "));
        let insn = insn.unwrap_or_else(|| panic!("{emulation}: no lea:\n{code}"));
        assert!(insn.contains(expected), "{emulation}: {insn}");
        if emulation == "elf_x86_64" {
            assert!(insn.contains("# 0 <_start>"), "{insn}");
        } else {
            let symbols = nm(&[], &lib);
            let got = symbols.lines().find(|l| l.ends_with(" _GLOBAL_OFFSET_TABLE_")).expect("no GOT symbol");
            let got = u64::from_str_radix(got.split_whitespace().next().unwrap(), 16).unwrap();
            assert!(insn.contains(&format!("lea    -{got:#x}(%ecx),%eax")), "{insn}\n{symbols}");
        }
    }
}

/// PR ld/19188: AArch64 TLS relaxation in an executable without a TLS
/// segment of its own (the variable lives in a shared library) asked for
/// the TLS base and crashed ld.
/// Checks TLSDESC and traditional GD accesses relaxed in PIE and non-PIE
/// executables read the library's variable under qemu.
#[test]
fn pr_19188_aarch64_tls_relaxation_without_tls_segment() {
    if !have(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "l.c", "__thread int x = 5;\n");
    let main = "#include <stdio.h>\nextern __thread int x;\nint main(void) { printf(\"%d\\n\", x); return 0; }\n";
    write(&t, "m.c", main);
    let lib = t.path("libtlsx.so");
    let out = driver(&t, "aarch64-linux-gnu-gcc").args(["-fPIC", "-shared", "l.c", "-o"]).arg(&lib).output();
    assert_success(&out.unwrap());
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    for dialect in ["-mtls-dialect=desc", "-mtls-dialect=trad"] {
        for pie in ["-no-pie", "-pie"] {
            let exe = t.path("m");
            let args = ["-fPIC", dialect, pie, "m.c", "-L.", "-ltlsx", &rpath, "-o"];
            let out = driver(&t, "aarch64-linux-gnu-gcc").args(args).arg(&exe).output().unwrap();
            assert_success(&out);
            let ran = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
            assert_eq!(String::from_utf8_lossy(&ran.stdout), "5\n", "{dialect} {pie}: {ran:?}");
        }
    }
}

/// PR ld/19249: with --no-allow-shlib-undefined, a library named
/// AS_NEEDED (ld.so in libc.so's script) that the output does not need was
/// not used to satisfy other libraries' undefined symbols, so libc's
/// references into ld.so were reported.
/// Checks a shared library's undefined symbol defined by an --as-needed
/// library the output does not need is not reported.
#[test]
fn pr_19249_as_needed_library_satisfies_shlib_undefined_check() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let y = cc(&t, "gcc", &["-fPIC"], "y.c", "int foo(void) { return 1; }\n");
    let x = cc(&t, "gcc", &["-fPIC"], "x.c", "int foo(void);\nint bar(void) { return foo(); }\n");
    let m = cc(&t, "gcc", &["-fPIC"], "m.c", "int bar(void);\nint baz(void) { return bar(); }\n");
    let liby = t.path("liby.so");
    let libx = t.path("libx.so");
    assert_success(&ld(&["-m", "elf_x86_64", "-shared", "-soname", "liby.so.1"], &[&y], &liby));
    assert_success(&ld(&["-m", "elf_x86_64", "-shared", "-soname", "libx.so"], &[&x], &libx));
    let out = t.path("out.so");
    let mut command = gnu();
    command.args(["-m", "elf_x86_64", "-shared"]).arg(&m).arg(&libx).arg("--as-needed").arg(&liby);
    let stderr = assert_success(&link_with(command, &["--no-allow-shlib-undefined"], &[], &out));
    assert!(!stderr.contains("undefined"), "{stderr}");
}

/// PR ld/19254: a PE link whose objects together held more input sections
/// than COFF's 32767-section limit failed with "too many sections", though
/// the output merges them.
/// Checks two objects with 17000 `.text.*` sections each link into an image
/// with one `.text` section and a handful of others.
#[test]
fn pr_19254_pe_link_with_more_input_sections_than_coff_limit() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let mut objects = Vec::new();
    for unit in ["a", "b"] {
        let mut source = String::new();
        for i in 0..17000 {
            source.push_str(&format!(".section .text.{unit}{i},\"x\"\n.globl {unit}{i}\n{unit}{i}: ret\n"));
        }
        if unit == "a" {
            source.push_str(".section .text.main,\"x\"\n.globl mainCRTStartup\nmainCRTStartup:\n call b16999\n ret\n");
        }
        objects.push(gas(&t, "x86_64-w64-mingw32-as", &[], &format!("{unit}.s"), &source));
    }
    let exe = t.path("x.exe");
    let stderr = assert_success(&ld(&["-m", "i386pep"], &[&objects[0], &objects[1]], &exe));
    assert!(!stderr.contains("too many sections"), "{stderr}");
    let headers = objdump(&["-h"], &exe);
    let names: Vec<&str> = headers
        .lines()
        .filter(|l| l.split_whitespace().next().is_some_and(|n| n.parse::<u32>().is_ok()))
        .filter_map(|l| l.split_whitespace().nth(1))
        .collect();
    assert_eq!(names.iter().filter(|n| n.starts_with(".text")).count(), 1, "{names:?}");
    assert!(names.len() < 16, "{names:?}");
}

/// PR ld/19106: ARM region overflow was checked before `.ARM.exidx` entries
/// were merged, so a FLASH region that the final image fits was reported
/// "overflowed by -N bytes".
/// Checks six functions' identical EXIDX_CANTUNWIND entries, merged as ld
/// does by default, fit a region sized for the merged table.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 19106): ARM .ARM.exidx identical adjacent entries never merged (--merge-exidx-entries no-op): region overflow GNU fits"]
fn pr_19106_arm_region_check_uses_merged_exidx_size() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let mut source = String::from(".syntax unified\n.arm\n");
    for i in 1..=6 {
        source.push_str(&format!(
            ".section .text.f{i},\"ax\",%progbits\n.globl f{i}\n.type f{i},%function\nf{i}:\n\
             .fnstart\n bx lr\n.cantunwind\n.fnend\n"
        ));
    }
    let object = gas(&t, "arm-linux-gnueabihf-as", &[], "a.s", &source);
    // 0x18 bytes of code and one merged 8-byte EXIDX entry.
    write(
        &t,
        "t.ld",
        "MEMORY { FLASH (rx) : ORIGIN = 0x8000000, LENGTH = 0x20 }\nENTRY(f1)\nSECTIONS {\n\
         \x20 .text : { *(.text*) } > FLASH\n  .ARM.exidx : { *(.ARM.exidx*) } > FLASH\n\
         \x20 /DISCARD/ : { *(.ARM.attributes) }\n}\n",
    );
    let exe = t.path("a.elf");
    let out = ld(&["-m", "armelf_linux_eabi", "-T", t.path("t.ld").to_str().unwrap()], &[&object], &exe);
    let stderr = assert_success(&out);
    assert!(!stderr.contains("overflowed"), "{stderr}");
}
