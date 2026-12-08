//! Batch b23: GNU ld PRs 20737-21342.

use super::*;

/// Link through `gcc`-style `compiler` with the GNU personality inside the
/// temp dir; the link must succeed. Returns the output path.
fn b23_driver_link(t: &TestDir, compiler: &str, args: &[&str], name: &str) -> PathBuf {
    let out = t.path(name);
    let result = driver(t, compiler).args(args).arg("-o").arg(&out).output().unwrap();
    assert_success(&result);
    out
}

/// The `(start, end)` address ranges of every FDE `objdump -Wf` lists.
fn b23_fde_ranges(image: &Path) -> Vec<(u64, u64)> {
    objdump(&["-Wf"], image)
        .lines()
        .filter(|line| line.contains(" FDE "))
        .filter_map(|line| {
            let pc = line.split("pc=").nth(1)?;
            let (start, end) = pc.trim().split_once("..")?;
            Some((u64::from_str_radix(start, 16).ok()?, u64::from_str_radix(end, 16).ok()?))
        })
        .collect()
}

/// `(name, address, size)` of every section whose name starts with `.plt`
/// and that holds code.
fn b23_plt_sections(image: &Path) -> Vec<(String, u64, u64)> {
    readelf_ok(&["-SW"], image)
        .lines()
        .filter_map(|line| {
            let line = line.split_once(']')?.1;
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() < 7 {
                return None;
            }
            let (name, kind, addr, size, flags) = (fields[0], fields[1], fields[2], fields[4], fields[6]);
            if !name.starts_with(".plt") || kind != "PROGBITS" || !flags.contains('X') {
                return None;
            }
            Some((name.to_owned(), u64::from_str_radix(addr, 16).ok()?, u64::from_str_radix(size, 16).ok()?))
        })
        .collect()
}

/// PR ld/20737: `-static -pie --no-dynamic-linker` on AArch64 and ARM left
/// an `R_*_ABS64`/`R_ARM_ABS32` dynamic relocation against an exported `i`.
/// Checks every dynamic relocation is RELATIVE and `.dynsym` exports nothing.
#[test]
fn pr_20737_static_pie_has_only_relative_relocations() {
    let a_src = "int i = 0;\nint foo(int *);\nvoid _start(void) { foo(&i); }\n";
    let b_src = "extern int i;\nstatic int *q = &i;\nint foo(int *p) { return p == q; }\n";
    let targets = [("aarch64-linux-gnu-gcc", "aarch64linux"), ("arm-linux-gnueabihf-gcc", "armelf_linux_eabi")];
    for (gcc, emulation) in targets {
        if !have(&[gcc]) {
            continue;
        }
        let t = TestDir::new();
        let a = cc(&t, gcc, &["-fPIC", "-O0"], "a.c", a_src);
        let b = cc(&t, gcc, &["-fPIC", "-O0"], "b.c", b_src);
        let out = t.path("a.out");
        let flags = ["-m", emulation, "-nostdlib", "-Bstatic", "-X", "-pie", "--no-dynamic-linker"];
        assert_success(&ld(&flags, &[&a, &b], &out));
        let relocs = readelf_ok(&["-rW"], &out);
        let types: Vec<&str> =
            relocs.lines().filter_map(|line| line.split_whitespace().nth(2)).filter(|f| f.starts_with("R_")).collect();
        assert!(!types.is_empty(), "{gcc}: no dynamic relocations at all:\n{relocs}");
        assert!(types.iter().all(|kind| kind.ends_with("_RELATIVE")), "{gcc}: non-relative dynamic reloc:\n{relocs}");
        let dynsym = readelf_ok(&["--dyn-syms", "-W"], &out);
        assert!(!dynsym.contains(" GLOBAL "), "{gcc}: static PIE exports symbols:\n{dynsym}");
        assert!(!readelf_ok(&["-lW"], &out).contains("INTERP"), "{gcc}: static PIE got an interpreter");
    }
}

/// PR ld/20784: an `-rpath` entry with an unrecognised `$TOKEN` sent the
/// search for a library's DT_NEEDED dependency into an endless loop, and
/// `${ORIGIN}` in braces was not understood. Checks the link with an unknown
/// token ends with an ordinary diagnostic and `${ORIGIN}/sub` finds the
/// dependency.
#[test]
fn pr_20784_rpath_tokens_in_needed_search() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir(t.path("sub")).unwrap();
    write(&t, "b.c", "int b(void) { return 7; }\n");
    write(&t, "a.c", "int b(void);\nint a(void) { return b(); }\n");
    write(&t, "m.c", "int a(void);\nint main(void) { return a(); }\n");
    b23_driver_link(&t, "gcc", &["-shared", "-fPIC", "b.c"], "sub/libb.so");
    b23_driver_link(&t, "gcc", &["-shared", "-fPIC", "a.c", "-Lsub", "-lb"], "liba.so");
    for unknown in ["-Wl,-rpath,$FOO/sub", "-Wl,-rpath,$LIB/x:${FOO}/y"] {
        let out = driver(&t, "gcc").args(["m.c", "-L.", "-la", unknown, "-o", "m"]).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{unknown}: libb.so should not have been found:\n{stderr}");
        assert!(!stderr.contains("panicked"), "{stderr}");
        assert!(stderr.contains("libb.so"), "{unknown}: {stderr}");
    }
    for origin in ["-Wl,-rpath,${ORIGIN}/sub", "-Wl,-rpath,$ORIGIN/sub"] {
        let exe = b23_driver_link(&t, "gcc", &["m.c", "-L.", "-la", origin], "m");
        // DT_RUNPATH does not apply to liba.so's own dependency at run time.
        let path = format!("{}:{}", t.dir.path().display(), t.path("sub").display());
        assert_eq!(run_with_library_path(&exe, path).status.code(), Some(7), "{origin}");
    }
}

/// The relocation lines of `readelf -rW` whose type is `R_68K_NONE`.
fn b23_m68k_none_relocs(image: &Path) -> Vec<String> {
    readelf_ok(&["-rW"], image).lines().filter(|line| line.contains("R_68K_NONE")).map(str::to_owned).collect()
}

/// PR ld/20796: on m68k, `--gc-sections -u buggy_symbol` against a shared
/// library left `R_68K_NONE` entries in `.rela.plt`, which glibc's lazy
/// binding rejects. Checks there are no NONE relocations and the program
/// runs.
#[test]
fn pr_20796_m68k_gc_sections_undefined_option_no_none_plt_relocs() {
    if !have(&["m68k-linux-gnu-gcc", "qemu-m68k-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "#include <stdio.h>\nint main(void) { printf(\"hello!\\n\"); return 0; }\n");
    write(&t, "b.c", "void buggy_symbol(void) {}\n");
    b23_driver_link(&t, "m68k-linux-gnu-gcc", &["-shared", "-fPIC", "b.c"], "libb.so");
    let args = ["a.c", "-L.", "-Wl,--gc-sections", "-Wl,-rpath=$ORIGIN", "-u", "buggy_symbol", "-lb"];
    let exe = b23_driver_link(&t, "m68k-linux-gnu-gcc", &args, "bug");
    let none = b23_m68k_none_relocs(&exe);
    assert!(none.is_empty(), "R_68K_NONE relocations:\n{}", none.join("\n"));
    let out = qemu_run("qemu-m68k-static", "/usr/m68k-linux-gnu", &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "hello!\n");
}

/// PR ld/20797: an ordinary m68k executable got zeroed `R_68K_NONE`
/// entries in `.rela.dyn` (allocated but unused dynamic relocations).
/// Checks a plain `int main(){}` link has none and runs.
#[test]
fn pr_20797_m68k_executable_no_none_relocs() {
    if !have(&["m68k-linux-gnu-gcc", "qemu-m68k-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "int main(void) { return 0; }\n");
    let exe = b23_driver_link(&t, "m68k-linux-gnu-gcc", &["a.c"], "a");
    let none = b23_m68k_none_relocs(&exe);
    assert!(none.is_empty(), "R_68K_NONE relocations:\n{}", none.join("\n"));
    let out = qemu_run("qemu-m68k-static", "/usr/m68k-linux-gnu", &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// PR ld/20800: `-mcmodel=large` PIC code calling `printf` through
/// `R_X86_64_PLTOFF64`, linked inside `--start-group`, failed with
/// "unresolvable R_X86_64_PLTOFF64 relocation". Checks PIE and non-PIE
/// links succeed and print.
#[test]
fn pr_20800_large_model_pltoff64_in_group() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = "#include <stdio.h>\nint main(void) { printf(\"Hello World\\n\"); return 0; }\n";
    let object = cc(&t, "gcc", &["-mcmodel=large", "-fno-builtin", "-fPIC"], "test.c", source);
    assert!(objdump(&["-dr"], &object).contains("R_X86_64_PLTOFF64"));
    let object = object.to_str().unwrap();
    for (mode, name) in [("-pie", "pie"), ("-no-pie", "nopie")] {
        let args = [mode, "-Wl,-rpath,/lib64", "-m64", "-Wl,--start-group", object, "-Wl,--end-group"];
        let exe = b23_driver_link(&t, "gcc", &args, name);
        let out = run(&exe);
        assert!(out.status.success(), "{mode}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "Hello World\n", "{mode}");
    }
}

/// PR ld/20815: a stray script (`gcc test.c pad.ld`) placing a section at
/// 0x200001, below the text, made it the first PT_LOAD while the PT_PHDR
/// was in no loaded segment; the kernel passed a bad AT_PHDR and ld.so
/// crashed. Checks PT_PHDR lies inside a PT_LOAD and the program runs.
#[test]
fn pr_20815_low_script_section_keeps_program_headers_loaded() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "test.c", "int main(void) { return 0; }\n");
    write(&t, "pad.ld", "SECTIONS\n{\n  .empty (0x200001) : {\n    __empty_segment = .;\n    . = . + 4;\n  }\n}\n");
    let exe = b23_driver_link(&t, "gcc", &["-no-pie", "test.c", "pad.ld"], "test");
    let headers = readelf_ok(&["-lW"], &exe);
    let segments: Vec<(String, u64, u64)> = headers
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() < 6 || !fields[1].starts_with("0x") {
                return None;
            }
            let vaddr = u64::from_str_radix(fields[2].trim_start_matches("0x"), 16).ok()?;
            let memsz = u64::from_str_radix(fields[5].trim_start_matches("0x"), 16).ok()?;
            Some((fields[0].to_owned(), vaddr, vaddr + memsz))
        })
        .collect();
    let phdr = segments.iter().find(|(kind, ..)| kind == "PHDR").expect("no PT_PHDR");
    assert!(
        segments.iter().any(|(kind, start, end)| kind == "LOAD" && *start <= phdr.1 && phdr.2 <= *end),
        "PT_PHDR is not inside any PT_LOAD:\n{headers}"
    );
    assert!(run(&exe).status.success(), "the program did not run:\n{headers}");
}

/// PR ld/20830: the `.plt.got` stubs had no linker-generated unwind info.
/// Checks that, for x86-64 and i386 shared objects (lazy and `-z now`),
/// every executable `.plt*` section is covered by FDEs.
#[test]
fn pr_20830_plt_sections_have_unwind_info() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let x86_64 = gas(
        &t,
        "as",
        &["--64"],
        "x86_64.s",
        "\t.text\n\t.globl foo\n\t.type foo, @function\nfoo:\n\t.cfi_startproc\n\tcall\tfunc@plt\n\
         \tmovq\tfunc@GOTPCREL(%rip), %rax\n\t.cfi_endproc\n",
    );
    let i386 = gas(
        &t,
        "as",
        &["--32"],
        "i386.s",
        "\t.text\n\t.globl foo\n\t.type foo, @function\nfoo:\n\t.cfi_startproc\n\tcall\tfunc@plt\n\
         \tmovl\tfunc@GOT(%ebx), %eax\n\t.cfi_endproc\n",
    );
    for (emulation, object) in [("elf_x86_64", &x86_64), ("elf_i386", &i386)] {
        for now in [&[][..], &["-z", "now"]] {
            let out = t.path(&format!("{emulation}{}.so", now.len()));
            let args = [&["-m", emulation, "-shared", "-z", "relro", "--ld-generated-unwind-info"][..], now].concat();
            assert_success(&ld(&args, &[object], &out));
            let plts = b23_plt_sections(&out);
            assert!(!plts.is_empty(), "{emulation} {now:?}: no PLT section");
            let fdes = b23_fde_ranges(&out);
            for (name, addr, size) in plts {
                let mut covered = addr;
                while covered < addr + size {
                    let Some(&(_, end)) = fdes.iter().find(|(start, end)| *start <= covered && covered < *end) else {
                        panic!("{emulation} {now:?}: {name} at {covered:#x} has no FDE; FDEs: {fdes:x?}");
                    };
                    covered = end;
                }
            }
        }
    }
}

/// PR ld/20882: with `--gc-sections`, a `.debug_info` relocation against a
/// hidden global defined in another object's `.debug_info` resolved to 0.
/// Checks the reported case and the upstream testcase, whose referenced
/// `.debug_abbrev` must also survive.
#[test]
fn pr_20882_gc_sections_debug_info_relocations() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let t1 = gas(
        &t,
        "as",
        &[],
        "t1.s",
        "\t.text\n\t.globl main\n\t.type main, @function\nmain:\n\tret\n\
         \t.section .debug_info,\"\",@progbits\n\t.long t.c.4903c230+2\n",
    );
    let t2 = gas(
        &t,
        "as",
        &[],
        "t2.s",
        "\t.section .debug_info,\"\",@progbits\n\t.hidden t.c.4903c230\n\t.globl t.c.4903c230\n\
         t.c.4903c230:\n\t.long 0x28\n",
    );
    let out = t.path("t");
    assert_success(&ld(&["--gc-sections", "--entry=main"], &[&t1, &t2], &out));
    let dump = readelf_ok(&["-x", ".debug_info"], &out);
    assert!(dump.contains("06000000 28000000"), "{dump}");

    let a = gas(
        &t,
        "as",
        &[],
        "a.s",
        "\t.text\n\t.globl main\n\t.type main, %function\nmain:\n\t.byte 0\n\
         \t.section .debug_info,\"\",%progbits\n\t.dc.a t.c.4903c230+2\n",
    );
    let b = gas(
        &t,
        "as",
        &[],
        "b.s",
        "\t.section .debug_info,\"\",%progbits\n\t.hidden t.c.4903c230\n\t.globl t.c.4903c230\n\
         t.c.4903c230:\n\t.dc.a .Ldebug_abbrev0\n\t.section .debug_abbrev,\"\",%progbits\n\
         .Ldebug_abbrev0:\n\t.byte 0x61\n\t.byte 0x62\n\t.byte 0x63\n\t.byte 0x64\n",
    );
    let c = gas(
        &t,
        "as",
        &[],
        "c.s",
        "\t.section .debug_info,\"\",%progbits\n\t.hidden t.c.4903c231\n\t.globl t.c.4903c231\n\
         t.c.4903c231:\n\t.byte 0x29\n",
    );
    let out = t.path("upstream");
    assert_success(&ld(&["--gc-sections", "-e", "main"], &[&a, &b, &c], &out));
    let info = readelf_ok(&["-x", ".debug_info"], &out);
    assert!(info.contains("0x00000000 0a000000 00000000 00000000 00000000"), "{info}");
    let abbrev = readelf_ok(&["-x", ".debug_abbrev"], &out);
    assert!(abbrev.contains("61626364"), "{abbrev}");
}

/// PR ld/20989: on 64-bit SPARC, the GOTDATA_OP sequence loading the
/// address of an undefined weak hidden function was relaxed to a non-zero
/// address, so `if (f) f();` called it and died with SIGILL. Checks the
/// loaded address is 0 and the guarded call is skipped.
#[test]
fn pr_20989_sparc64_gdop_undefined_weak_hidden_is_null() {
    if !have(&["sparc64-linux-gnu-as", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "sparc64-linux-gnu-as",
        &["-K", "PIC"],
        "a.s",
        "\t.weak\tfoo\n\t.hidden\tfoo\n\t.type\tfoo, #function\n\t.text\n\t.globl\t_start\n\
         \t.type\t_start, #function\n_start:\n\
         \tsethi\t%hi(_GLOBAL_OFFSET_TABLE_), %l7\n\tor\t%l7, %lo(_GLOBAL_OFFSET_TABLE_), %l7\n\
         \tsethi\t%gdop_hix22(foo), %l1\n\txor\t%l1, %gdop_lox10(foo), %l1\n\
         \tldx\t[%l7 + %l1], %l2, %gdop(foo)\n\tmov\t0, %o0\n\tbrz,pn\t%l2, 1f\n\t nop\n\
         \tcall\tfoo\n\t nop\n\tmov\t3, %o0\n1:\tmov\t1, %g1\n\tta\t0x6d\n",
    );
    let exe = t.path("a");
    assert_success(&ld(&["-m", "elf64_sparc", "-static"], &[&object], &exe));
    let out = Command::new("qemu-sparc64-static").arg(&exe).output().unwrap();
    assert_eq!(out.status.code(), Some(0), "undefined weak hidden `foo` was not null");
}

/// PR ld/21086: `-static` with `--dynamic-list` produced a `.dynamic`
/// section and a PT_INTERP naming a non-existent loader. Checks the static
/// executable has neither and runs.
#[test]
fn pr_21086_static_with_dynamic_list_stays_static() {
    if !elf_x86_64_host() || !glibc_static_available() {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "#include <stdio.h>\nint main(void) { printf(\"PASS\\n\"); return 0; }\n");
    write(&t, "foo.list", "{\n  main;\n};\n");
    let exe = b23_driver_link(&t, "gcc", &["-static", "-Wl,--dynamic-list=foo.list", "a.c"], "a");
    let headers = readelf_ok(&["-lW"], &exe);
    assert!(!headers.contains("INTERP"), "{headers}");
    assert!(!headers.contains("DYNAMIC"), "{headers}");
    let out = run(&exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "PASS\n");
}

/// PR ld/21250: `--sysroot` on an ld built without `--with-sysroot` still
/// searched the host's default directories, so `-lc` was found outside the
/// sysroot. Checks `-lc` is not found under an empty sysroot.
#[test]
fn pr_21250_sysroot_does_not_search_host_directories() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir(t.path("empty")).unwrap();
    let object = gas(&t, "as", &[], "m.s", ".globl _start\n.text\n_start: ret\n");
    let sysroot = format!("--sysroot={}", t.path("empty").display());
    let stderr = rejected(&ld(&[&sysroot, "-lc"], &[&object], &t.path("x")));
    assert!(stderr.contains("-lc"), "{stderr}");
}

/// PR ld/21251: `$SYSROOT` as a prefix in `-L` and in a script's `INPUT`
/// means the sysroot, like `=`. Checks both find a file under the sysroot.
#[test]
fn pr_21251_sysroot_token_in_library_path_and_input() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir_all(t.path("sr/lib")).unwrap();
    let value = gas(&t, "as", &[], "v.s", ".globl val\n.data\nval: .long 42\n");
    std::fs::copy(&value, t.path("sr/lib/vobj.o")).unwrap();
    checked(Command::new("ar").arg("rc").arg(t.path("sr/lib/libv.a")).arg(&value));
    let main = gas(&t, "as", &[], "m.s", ".globl _start\n.text\n_start: mov val(%rip), %edi\nmov $60, %eax\nsyscall\n");
    let sysroot = format!("--sysroot={}", t.path("sr").display());
    let exe = t.path("a1");
    assert_success(&ld(&[&sysroot, "-L$SYSROOT/lib", main.to_str().unwrap(), "-lv"], &[], &exe));
    assert_eq!(run(&exe).status.code(), Some(42));
    write(&t, "in.ld", "INPUT($SYSROOT/lib/vobj.o)\n");
    let exe = t.path("a2");
    assert_success(&ld(&[&sysroot], &[&main, &t.path("in.ld")], &exe));
    assert_eq!(run(&exe).status.code(), Some(42));
}

/// PR ld/21274: auto-importing a DLL data symbol with a very long
/// (mangled) name overflowed a fixed 300-byte buffer in
/// `pe_create_import_fixup` and crashed ld. Checks a 600-character name
/// links, both directly against the DLL and through its import library, and
/// is imported in full.
#[test]
fn pr_21274_pe_auto_import_long_symbol_name() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let name = format!("v_{}", "x".repeat(600));
    let compiler = "x86_64-w64-mingw32-gcc";
    cc(&t, compiler, &[], "d.c", &format!("int {name} = 42;\n"));
    cc(&t, compiler, &[], "m.c", &format!("extern int {name};\nint main(void) {{ return {name}; }}\n"));
    assert_success(&mingw_link(&t, compiler, &["-shared", "d.o", "-Wl,--out-implib,libd.dll.a"], &t.path("d.dll")));
    for (args, exe) in [(&["m.o", "d.dll"][..], "direct.exe"), (&["m.o", "-L.", "-ld"], "implib.exe")] {
        let exe = t.path(exe);
        assert_success(&mingw_link(&t, compiler, args, &exe));
        let imports = tool_stdout("x86_64-w64-mingw32-objdump", &["-p"], &exe);
        let section = imports.split("DLL Name: d.dll").nth(1).unwrap_or_else(|| panic!("no d.dll import:\n{imports}"));
        assert!(section.split("DLL Name:").next().unwrap().contains(&format!(" {name}\n")), "{imports}");
    }
}

/// PR ld/21168: i386 `lea foo@GOT, %ecx` (R_386_GOT32 with no base register)
/// in a shared object was refused, though it only loads the GOT offset and
/// is used with a GOT base register later. Checks the library links and
/// returns `&foo`.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 21168): i386 -shared: lea foo@GOT,%reg (R_386_GOT32 no base) refused; GNU accepts (compatibility.md claims GNU parity, wrong for lea)"]
fn pr_21168_i386_lea_got_without_base_register_in_shared_object() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "b.S",
        "\t.text\n\t.globl\tbar\n\t.type\tbar, @function\nbar:\n\tcall\t__x86.get_pc_thunk.ax\n\
         \taddl\t$_GLOBAL_OFFSET_TABLE_, %eax\n\tlea\tfoo@GOT, %ecx\n\tmov\t(%eax,%ecx,1), %eax\n\tret\n\
         \t.section\t.text.__x86.get_pc_thunk.ax,\"axG\",@progbits,__x86.get_pc_thunk.ax,comdat\n\
         \t.globl\t__x86.get_pc_thunk.ax\n\t.hidden\t__x86.get_pc_thunk.ax\n\
         \t.type\t__x86.get_pc_thunk.ax, @function\n__x86.get_pc_thunk.ax:\n\tmovl\t(%esp), %eax\n\tret\n\
         \t.section\t.note.GNU-stack,\"\",@progbits\n",
    );
    let lib = t.path("libpr21168.so");
    let out = ld(&["-m", "elf_i386", "-shared"], &[&object], &lib);
    assert_success(&out);
    write(
        &t,
        "a.c",
        "#include <stdio.h>\nint foo = 1;\nextern int *bar(void);\n\
         int main(void) { if (bar() == &foo) printf(\"PASS\\n\"); return 0; }\n",
    );
    let probe = Command::new("gcc").args(["-m32", "-c", "-o"]).arg(t.path("probe.o")).arg(t.path("a.c")).output();
    if !probe.is_ok_and(|out| out.status.success()) {
        eprintln!("skipping run: no -m32 toolchain");
        return;
    }
    let exe = b23_driver_link(&t, "gcc", &["-m32", "a.c", "-L.", "-lpr21168"], "a");
    let out = run_with_library_path(&exe, t.dir.path());
    assert_eq!(String::from_utf8_lossy(&out.stdout), "PASS\n");
}
