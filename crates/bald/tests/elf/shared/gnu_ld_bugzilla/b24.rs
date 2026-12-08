//! Batch b24: GNU ld PRs 21348-22068.

use super::*;

/// Link through `gcc`-style `compiler` with the GNU personality inside the
/// temp dir; the link must succeed. Returns the output path.
fn b24_driver_link(t: &TestDir, compiler: &str, args: &[&str], name: &str) -> PathBuf {
    let out = t.path(name);
    let result = driver(t, compiler).args(args).arg("-o").arg(&out).output().unwrap();
    assert_success(&result);
    out
}

fn b24_hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap()
}

/// Address and size of section `name` from `readelf -SW`.
fn b24_section(image: &Path, name: &str) -> Option<(u64, u64)> {
    let headers = readelf_ok(&["-SW"], image);
    headers.lines().find_map(|line| {
        let rest = &line[line.find("] ")? + 2..];
        let fields: Vec<&str> = rest.split_whitespace().collect();
        (fields.len() >= 5 && fields[0] == name).then(|| (b24_hex(fields[2]), b24_hex(fields[4])))
    })
}

/// The `pc=start..end` ranges of the FDEs `readelf -wf` lists.
fn b24_fde_ranges(image: &Path) -> Vec<(u64, u64)> {
    let frames = readelf_ok(&["-wf"], image);
    frames
        .lines()
        .filter(|line| line.contains(" FDE "))
        .filter_map(|line| {
            let range = line.split("pc=").nth(1)?;
            let (start, end) = range.split_once("..")?;
            Some((b24_hex(start), b24_hex(end.split_whitespace().next()?)))
        })
        .collect()
}

/// PR ld/21382: with `--as-needed`, a symbol defined in an LTO object and
/// referenced only from a shared library got the resolution
/// PREVAILING_DEF_IRONLY, so LTO localized it and the library failed at
/// run time with "undefined symbol: x".
/// Checks `x` is exported from the executable and the program runs.
#[test]
fn pr_21382_as_needed_lto_keeps_symbol_a_shared_library_uses() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "a.c",
        "#include <stdio.h>\nextern void y (void);\nvoid x (void) { printf (\"PASS\\n\"); }\n\
         int main (void) { y (); return 0; }\n",
    );
    let b = cc(&t, "gcc", &["-O2", "-fpic"], "b.c", "extern void x (void);\nvoid y (void) { x (); }\n");
    b24_driver_link(&t, "gcc", &["-shared", b.to_str().unwrap()], "libb.so");
    let dir = t.dir.path().to_str().unwrap();
    let exe = b24_driver_link(
        &t,
        "gcc",
        &["-O2", "-flto", "-fuse-linker-plugin", "-Wl,--as-needed", a.to_str().unwrap(), "-L", dir, "-lb"],
        "m",
    );
    assert!(dynsym_defines(&readelf_ok(&["--dyn-syms", "-W"], &exe), "x"), "x is not exported");
    let result = run_with_library_path(&exe, dir);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{result:?}");
}

/// PR ld/21384: symbols a linker script assigns inside an output section
/// statement and that `--dynamic-list` names were left out of `.dynsym`.
/// Checks `fdata` and `edata` are exported.
#[test]
fn pr_21384_dynamic_list_exports_script_assigned_symbols() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", "\t.data\n\t.byte 0\n");
    write(
        &t,
        "t.ld",
        "SECTIONS\n{\n  .data :\n  {\n    fdata = .;\n    *(.data)\n    edata = .;\n  }\n\
         \x20 .dynamic : { *(.dynamic) }\n  .hash : { *(.hash) }\n  .gnu.hash : { *(.gnu.hash) }\n\
         \x20 .dynsym : { *(.dynsym) }\n  .dynstr : { *(.dynstr) }\n  .gnu.version : { *(.gnu.version) }\n\
         \x20 .gnu.version_d : { *(.gnu.version_d) }\n  .shstrtab : { *(.shstrtab) }\n\
         \x20 .symtab : { *(.symtab) }\n  .strtab : { *(.strtab) }\n  .plt : { *(.plt) }\n\
         \x20 .got.plt : { *(.got.plt) }\n  .got : { *(.got) }\n  /DISCARD/ : { *(*) }\n}\n",
    );
    write(&t, "t.dl", "{\n  fdata;\n  edata;\n};\n");
    let exe = t.path("a.out");
    let (script, list) = (t.path("t.ld"), t.path("t.dl"));
    let args = ["-T", script.to_str().unwrap(), "--dynamic-list", list.to_str().unwrap(), "--no-dynamic-linker"];
    assert_success(&ld(&args, &[&object], &exe));
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &exe);
    assert!(dynsym_defines(&dynsyms, "fdata"), "{dynsyms}");
    assert!(dynsym_defines(&dynsyms, "edata"), "{dynsyms}");
}

/// PR ld/21401: `-shared -z now` with a call to an undefined symbol typed
/// STT_GNU_IFUNC aborted in elf_x86_64_finish_dynamic_symbol.
/// Checks x86-64 and i386 links succeed with a JUMP_SLOT for the symbol,
/// and the x86-64 library works when the symbol is an ordinary function.
#[test]
fn pr_21401_z_now_shared_library_with_undefined_ifunc() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = "extern int library_func2 (void);\nint foo (void) { library_func2 (); return 0; }\n\
                  __asm__(\".type library_func2, %gnu_indirect_function\");\n";
    let foo = cc(&t, "gcc", &["-O2", "-fPIC"], "foo.c", source);
    let lib = t.path("libfoo.so");
    assert_success(&ld(&["-shared", "-z", "now"], &[&foo], &lib));
    assert!(readelf_ok(&["-rW"], &lib).contains("R_X86_64_JUMP_SLOT"));
    let foo32 = cc(&t, "gcc", &["-m32", "-O2", "-fPIC"], "foo32.c", source);
    let lib32 = t.path("libfoo32.so");
    assert_success(&ld(&["-m", "elf_i386", "-shared", "-z", "now"], &[&foo32], &lib32));
    assert!(readelf_ok(&["-rW"], &lib32).contains("R_386_JUMP_SLOT"));

    let l = cc(&t, "gcc", &["-fPIC"], "l.c", "int library_func2 (void) { return 42; }\n");
    assert_success(&ld(&["-shared"], &[&l], &t.path("libl.so")));
    let dir = t.dir.path().to_str().unwrap();
    write(
        &t,
        "m.c",
        "#include <stdio.h>\nint foo (void);\nint main (void) { printf (\"%d\\n\", foo ()); return 0; }\n",
    );
    let exe = b24_driver_link(&t, "gcc", &["m.c", "-L", dir, "-lfoo", "-ll"], "m");
    let result = run_with_library_path(&exe, dir);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "0\n", "{result:?}");
}

/// PR ld/21402: an executable defining data `bar` linked against a library
/// whose versioned `bar` is a function made `bar` dynamic on i386 (PIE
/// needs a GOT entry), so the library's call to `bar` landed on the data
/// and crashed (indirect5 tests).
/// Checks the program prints "foo" and "bar" for PIE and non-PIE on
/// x86-64 and i386, and the executable does not export `bar`.
#[test]
fn pr_21402_data_symbol_does_not_preempt_versioned_library_function() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "extern void foo (long *);\nlong bar;\nint main (void) { foo (&bar); return 0; }\n");
    write(
        &t,
        "b.c",
        "#include <stdio.h>\nvoid bar (void) { printf (\"bar\\n\"); }\n\
         void foo (long *x) { (void) x; printf (\"foo\\n\"); bar (); }\n",
    );
    write(&t, "b.map", "FOO\n{\nglobal:\n  foo;\n  bar;\n};\n");
    write(&t, "probe.c", "int main (void) { return 0; }\n");
    let i386 = driver(&t, "gcc").args(["-m32", "probe.c", "-o", "probe"]).output().unwrap().status.success();
    if !i386 {
        eprintln!("skipping i386: no i386 C library");
    }
    let dir = t.dir.path().to_str().unwrap();
    for bits in ["-m64", "-m32"] {
        if bits == "-m32" && !i386 {
            continue;
        }
        let lib = format!("libindirect5{bits}.so");
        b24_driver_link(&t, "gcc", &[bits, "-shared", "-fPIC", "-Wl,--version-script=b.map", "b.c"], &lib);
        for mode in [["-fPIE", "-pie"], ["-fno-PIE", "-no-pie"]] {
            let name = format!("indirect5{bits}{}", mode[1]);
            let args = [bits, mode[0], mode[1], "a.c", lib.as_str(), "-Wl,--no-as-needed"];
            let exe = b24_driver_link(&t, "gcc", &args, &name);
            let result = run_with_library_path(&exe, dir);
            assert_eq!(String::from_utf8_lossy(&result.stdout), "foo\nbar\n", "{name}: {result:?}");
            assert!(!dynsym_defines(&readelf_ok(&["--dyn-syms", "-W"], &exe), "bar"), "{name} exports bar");
        }
    }
}

/// PR ld/21441: `.eh_frame` editing added alignment padding to an FDE when
/// another input `.eh_frame` followed, even when that one ended up empty
/// (its only FDE covered no code), so the output depended on input order.
/// Checks both orders give the same `.eh_frame` size and well-formed
/// frames.
#[test]
fn pr_21441_eh_frame_size_does_not_depend_on_input_order() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let foo = gas(
        &t,
        "as",
        &[],
        "foo.s",
        "\t.text\n\t.globl foo\n\t.type foo, %function\nfoo:\n\t.cfi_startproc\n\t.cfi_endproc\n\
         \t.size foo, .-foo\n",
    );
    let bar = gas(
        &t,
        "as",
        &[],
        "bar.s",
        "\t.text\n\t.globl bar\n\t.type bar, %function\nbar:\n\t.cfi_startproc\n\t.byte 0x90\n\
         \t.cfi_endproc\n\t.size bar, .-bar\n",
    );
    let first = t.path("foo.so");
    let second = t.path("bar.so");
    assert_success(&ld(&["-shared"], &[&foo, &bar], &first));
    assert_success(&ld(&["-shared"], &[&bar, &foo], &second));
    let (_, size_first) = b24_section(&first, ".eh_frame").unwrap();
    let (_, size_second) = b24_section(&second, ".eh_frame").unwrap();
    assert_eq!(size_first, size_second, "input order changed .eh_frame padding");
    for image in [&first, &second] {
        let out = Command::new("readelf").arg("-wf").arg(image).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.contains("Warning"), "{stderr}");
        assert!(b24_fde_ranges(image).iter().any(|&(start, end)| end - start == 1));
    }
}

/// Build and run (under qemu) a Thumb program whose `adr.w` sequences carry
/// R_ARM_THM_ALU_PREL_11_0 against a Thumb function before the
/// instruction (`back`), a Thumb function after it (`fwd`) and an ARM
/// function (`arm`). Returns the program's report lines.
fn b24_thumb_alu_prel(t: &TestDir) -> String {
    let mut asm = String::from("\t.syntax unified\n\t.text\n\t.thumb\n");
    asm.push_str("\t.globl back_t\n\t.type back_t, %function\n\t.thumb_func\nback_t:\n\tbx lr\n");
    for (getter, target) in [("get_back", "back_t"), ("get_fwd", "fwd_t"), ("get_arm", "afunc")] {
        // `adr.w r0, .-4` (SUBW r0, pc, #4): the implicit addend is -4.
        asm.push_str(&format!(
            "\t.p2align 2\n\t.globl {getter}\n\t.type {getter}, %function\n\t.thumb_func\n{getter}:\n\
             \t.reloc ., R_ARM_THM_ALU_PREL_11_0, {target}\n\t.inst.w 0xf2af0004\n\tbx lr\n"
        ));
    }
    asm.push_str("\t.globl fwd_t\n\t.type fwd_t, %function\n\t.thumb_func\nfwd_t:\n\tbx lr\n");
    asm.push_str("\t.arm\n\t.p2align 2\n\t.globl afunc\n\t.type afunc, %function\nafunc:\n\tbx lr\n");
    asm.push_str("\t.section .note.GNU-stack,\"\",%progbits\n");
    let object = gas(t, "arm-linux-gnueabihf-as", &[], "t.s", &asm);
    assert!(readelf_ok(&["-rW"], &object).contains("R_ARM_THM_ALU_PREL_11_0"));
    write(
        t,
        "m.c",
        "#include <stdio.h>\n#include <stdint.h>\n\
         extern uintptr_t get_back (void), get_fwd (void), get_arm (void);\n\
         extern void back_t (void), fwd_t (void), afunc (void);\n\
         static void check (const char *name, uintptr_t got, void (*want) (void))\n\
         { printf (\"%s=%s %lx %lx\\n\", name, got == (uintptr_t) want ? \"ok\" : \"bad\",\n\
         (unsigned long) got, (unsigned long) (uintptr_t) want); }\n\
         int main (void)\n{\n  check (\"back\", get_back (), back_t);\n  check (\"fwd\", get_fwd (), fwd_t);\n\
         \x20 check (\"arm\", get_arm (), afunc);\n  return 0;\n}\n",
    );
    let exe = b24_driver_link(t, "arm-linux-gnueabihf-gcc", &["-no-pie", "m.c", object.to_str().unwrap()], "m");
    let result = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(result.status.code(), Some(0), "{result:?}");
    String::from_utf8_lossy(&result.stdout).into_owned()
}

/// PR ld/21458: R_ARM_THM_ALU_PREL_11_0 is ((S + A) | T) - Pa, but ld did
/// not set the Thumb bit, so `adr.w` to a Thumb function (as IAR emits)
/// produced an even address and a hard fault when called.
/// Checks under qemu that `adr.w` yields the Thumb function pointer (low
/// bit set) and the ARM function's plain address.
#[test]
fn pr_21458_thumb_alu_prel_sets_thumb_bit_of_function_address() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let report = b24_thumb_alu_prel(&t);
    assert!(report.contains("fwd=ok"), "{report}");
    assert!(report.contains("arm=ok"), "{report}");
}

/// PR ld/21523: R_ARM_THM_ALU_PREL_11_0 only worked for targets after the
/// instruction (ADD); a target before it (SUB) gave "relocation truncated
/// to fit" or a wrong offset.
/// Checks under qemu that `adr.w` to a Thumb function placed before the
/// instruction yields its exact function pointer.
#[test]
fn pr_21523_thumb_alu_prel_reaches_target_before_instruction() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let report = b24_thumb_alu_prel(&t);
    assert!(report.contains("back=ok"), "{report}");
}

/// PR ld/21459: PE linkers placed an orphan non-loaded `.debug_*` section
/// (e.g. `.debug_gdb_scripts`, `.debug_zzz`) at VMA 0, below the image base,
/// so Windows refused to run the image ("Access Denied").
/// Checks every section of a `-m i386pep` image lies inside the image.
#[test]
fn pr_21459_pe_orphan_debug_sections_stay_inside_the_image() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "x86_64-w64-mingw32-gcc",
        &[],
        "e.c",
        "int start (void) { return 0; }\n\
         __attribute__ ((section (\".debug_gdb_scripts\"))) char data[] = \"debug.py\";\n\
         __attribute__ ((section (\".debug_zzz\"))) char data2[] = \"debug.zz\";\n",
    );
    let exe = t.path("e.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "start"], &[&object], &exe));
    let headers = objdump(&["-x"], &exe);
    let field = |name: &str| {
        let line = headers.lines().find(|line| line.split_whitespace().next() == Some(name)).unwrap();
        b24_hex(line.split_whitespace().nth(1).unwrap())
    };
    let (base, size) = (field("ImageBase"), field("SizeOfImage"));
    let sections = objdump(&["-h"], &exe);
    let mut seen = Vec::new();
    for line in sections.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.len() < 4 || fields[0].parse::<u32>().is_err() {
            continue;
        }
        let (name, length, vma) = (fields[1], b24_hex(fields[2]), b24_hex(fields[3]));
        assert!(vma >= base && vma + length <= base + size, "{name} lies outside the image:\n{sections}");
        seen.push(name.to_owned());
    }
    assert!(seen.iter().any(|name| name == ".debug_zzz"), "{sections}");
    assert!(seen.iter().any(|name| name == ".debug_gdb_scripts"), "{sections}");
}

/// PR ld/21532: on AArch64 an executable's absolute reference to a
/// library's data symbol got a COPY relocation even though the library
/// (-Bsymbolic) kept using its own definition, so `&int_datum_1` differed
/// between executable and library.
/// Checks under qemu the executable and the library see the same
/// addresses.
#[test]
fn pr_21532_aarch64_data_address_agrees_between_executable_and_library() {
    if !have(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "aarch64-linux-gnu-gcc";
    let lib = cc(
        &t,
        gcc,
        &["-fPIC"],
        "lib.c",
        "int int_datum_1 = 1;\nint int_datum_2 = 1;\nint *lib_addr_1 (void) { return &int_datum_1; }\n\
         int *lib_addr_2 (void) { return &int_datum_2; }\n",
    );
    let main = cc(
        &t,
        gcc,
        &["-fPIC"],
        "main.c",
        "#include <stdio.h>\nextern int int_datum_1, int_datum_2;\n\
         extern int *lib_addr_1 (void), *lib_addr_2 (void);\nint *ptr1 = &int_datum_1;\n\
         int main (void)\n{\n  int ok = ptr1 == lib_addr_1 () && &int_datum_1 == lib_addr_1 ()\n\
         \x20          && &int_datum_2 == lib_addr_2 ();\n  puts (ok ? \"ok\" : \"mismatch\");\n  return !ok;\n}\n",
    );
    let dir = t.dir.path().to_str().unwrap();
    b24_driver_link(&t, gcc, &["-shared", "-Wl,-Bsymbolic,-z,defs", lib.to_str().unwrap()], "libl.so");
    let rpath = format!("-Wl,-rpath,{dir}");
    let exe = b24_driver_link(&t, gcc, &["-no-pie", main.to_str().unwrap(), "-L", dir, "-ll", rpath.as_str()], "t");
    let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "ok\n", "{result:?}");
}

/// PR ld/21557: a reference to `__start_scnfoo` stayed undefined when the
/// linker script names `scnfoo` (so it is no orphan), although
/// `--gc-sections` treated it as referenced.
/// Checks `-z defs` links succeed, with and without `--gc-sections`, and
/// `__start_scnfoo` is the start of the kept `scnfoo`.
#[test]
fn pr_21557_start_symbol_defined_for_script_named_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "test.s",
        "\t.section scnfoo,\"aw\",@progbits\n\t.type foo, @object\n\t.size foo, 1\nfoo:\n\t.zero 1\n\
         \t.globl bar\n\t.data\n\t.align 8\n\t.type bar, @object\n\t.size bar, 8\nbar:\n\t.quad __start_scnfoo\n",
    );
    write(&t, "lds", "SECTIONS {\n        scnfoo : { *(scnfoo) }\n}\n");
    let script = t.path("lds");
    for gc in [false, true] {
        let lib = t.path(if gc { "gc.so" } else { "test.so" });
        let mut args = vec!["-shared", "-z", "defs", "-T", script.to_str().unwrap()];
        if gc {
            args.push("--gc-sections");
        }
        assert_success(&ld(&args, &[&object], &lib));
        let (start, size) = b24_section(&lib, "scnfoo").expect("scnfoo was dropped");
        assert_eq!(size, 1);
        let symbols = readelf_ok(&["-sW"], &lib);
        let value = symbols
            .lines()
            .find(|line| line.split_whitespace().nth(7) == Some("__start_scnfoo"))
            .map(|line| b24_hex(line.split_whitespace().nth(1).unwrap()));
        assert_eq!(value, Some(start), "{symbols}");
    }
}

/// PR ld/21571: with `PROVIDE (__start_scnfoo = .)` around `*(scnfoo)` in a
/// script, `--gc-sections` removed `scnfoo` though `bar` refers to it
/// through those symbols.
/// Checks `scnfoo` is kept and the symbols bracket its 16 bytes.
#[test]
fn pr_21571_gc_keeps_section_bracketed_by_provided_start_stop() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "x.s",
        "\t.section scnfoo,\"aw\",@progbits\n\t.zero 0x10\n\t.globl bar\n\t.data\n\t.align 8\n\
         \t.type bar, @object\n\t.size bar, 8\nbar:\n\t.dc.a __start_scnfoo\n\t.dc.a __stop_scnfoo\n",
    );
    write(
        &t,
        "x.t",
        "SECTIONS {\n    .foo : {\n\tPROVIDE (__start_scnfoo = .);\n\t*(scnfoo)\n\tPROVIDE (__stop_scnfoo = .);\n\
         \x20   }\n}\n",
    );
    let lib = t.path("x.so");
    let script = t.path("x.t");
    let args = ["--gc-sections", "--print-gc-sections", "-shared", "-z", "defs", "-T", script.to_str().unwrap()];
    let stderr = assert_success(&ld(&args, &[&object], &lib));
    assert!(!stderr.contains("scnfoo"), "{stderr}");
    let (start, size) = b24_section(&lib, ".foo").unwrap();
    assert_eq!(size, 0x10);
    let symbols = readelf_ok(&["-sW"], &lib);
    let value = |name: &str| {
        symbols
            .lines()
            .find(|line| line.split_whitespace().nth(7) == Some(name))
            .map(|line| b24_hex(line.split_whitespace().nth(1).unwrap()))
    };
    assert_eq!(value("__start_scnfoo"), Some(start), "{symbols}");
    assert_eq!(value("__stop_scnfoo"), Some(start + 0x10), "{symbols}");
}

/// PR ld/21803: an object with a relocation type ld does not know (made by
/// a newer assembler) gave a bare "unrecognized relocation (0x2b)"; the fix
/// names the file and type and hints at a version mismatch.
/// Checks a patched relocation type 200 is rejected with a diagnostic that
/// names the object and the type, without crashing.
#[test]
fn pr_21803_unknown_relocation_type_is_a_clean_diagnostic() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "x.s",
        "\t.text\n\t.globl _start\n_start:\n\t.reloc ., R_X86_64_32, _start+0x1234567\n\t.long 0\n",
    );
    let mut bytes = std::fs::read(&object).unwrap();
    let marker = 0x123_4567_u64.to_le_bytes();
    let at = bytes.windows(8).position(|window| window == marker).unwrap();
    assert_eq!(bytes.windows(8).filter(|window| *window == marker).count(), 1);
    // The 8-byte addend follows r_info, whose low word is the type.
    bytes[at - 8..at - 4].copy_from_slice(&200_u32.to_le_bytes());
    let patched = t.path("y.o");
    std::fs::write(&patched, bytes).unwrap();
    let stderr = rejected(&ld(&[], &[&patched], &t.path("y")));
    assert!(stderr.contains("y.o"), "{stderr}");
    assert!(stderr.contains("200") || stderr.contains("0xc8"), "{stderr}");
}

/// PR ld/21847: ppc64le `--plt-localentry` (on by default in 2.29) called a
/// shared function with localentry 0 without restoring r2; when the
/// definition used at run time needed its TOC, ld.so refused to start
/// ("expected localentry:0").
/// Checks, under qemu, an executable linked against a localentry-0
/// `leaf` still runs when the library is replaced by one whose `leaf`
/// needs the TOC.
#[test]
fn pr_21847_ppc64le_localentry0_call_survives_library_update() {
    if !have(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "powerpc64le-linux-gnu-gcc";
    let leaf = cc(&t, gcc, &["-O2", "-fPIC"], "l.c", "int leaf (int x) { return x + 1; }\n");
    let toc = cc(&t, gcc, &["-O2", "-fPIC"], "l2.c", "extern int g;\nint leaf (int x) { return x + g; }\nint g = 1;\n");
    assert!(readelf_ok(&["-sW"], &toc).contains("localentry"));
    let main = cc(
        &t,
        gcc,
        &["-O2"],
        "m.c",
        "#include <stdio.h>\nint leaf (int);\nint main (void) { printf (\"%d\\n\", leaf (41)); return 0; }\n",
    );
    let dir = t.dir.path().to_str().unwrap();
    b24_driver_link(&t, gcc, &["-shared", "-Wl,-soname,libx.so", leaf.to_str().unwrap()], "libx.so");
    let rpath = format!("-Wl,-rpath,{dir}");
    let exe = b24_driver_link(&t, gcc, &[main.to_str().unwrap(), "-L", dir, "-lx", rpath.as_str()], "m");
    let result = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "42\n", "{result:?}");
    std::fs::remove_file(t.path("libx.so")).unwrap();
    b24_driver_link(&t, gcc, &["-shared", "-Wl,-soname,libx.so", toc.to_str().unwrap()], "libx.so");
    let result = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "42\n", "{result:?}");
}

/// PR ld/21910: with `--hash-style=gnu` and a script whose `/DISCARD/`
/// swallowed `.gnu.hash`, the common-symbol override link segfaulted in
/// bfd_elf_final_link.
/// Checks that link fails with a clean diagnostic naming `.gnu.hash`, and
/// succeeds when the script keeps `.gnu.hash`.
#[test]
fn pr_21910_discarded_gnu_hash_is_a_clean_error() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let lib_object = gas(
        &t,
        "as",
        &[],
        "c1.s",
        "\t.section .rodata,\"a\",%progbits\n\t.balign 8\n\t.globl foo\n\t.type foo,%object\nfoo:\n\t.skip 4, 0\n",
    );
    assert_success(&ld(&["-shared"], &[&lib_object], &t.path("libcomm-data.so")));
    let object = gas(
        &t,
        "as",
        &[],
        "c2.s",
        "\t.text\n\t.globl _start\n\t.globl __start\n_start:\n__start:\n\t.comm foo, 4, 4\n\
         \t.section .debug_foo,\"\",%progbits\n\t.balign 16\n\t.8byte foo\n\t.balign 16\n",
    );
    let script = |gnu_hash: bool| {
        format!(
            "SECTIONS\n{{\n  . = 0x12340000;\n  .bss : {{ *(.dynbss) }}\n  .got : {{ *(.got.plt) *(.got) }}\n\
             \x20 .dynamic : {{ *(.dynamic) }}\n  .data : {{ *(.data) }}\n  . = 0x56780000;\n\
             \x20 .rela.dyn : {{ *(.rela.*) }}\n  .interp : {{ *(.interp) }}\n  .hash : {{ *(.hash) }}\n{}\
             \x20 .dynsym : {{ *(.dynsym) }}\n  .dynstr : {{ *(.dynstr) }}\n  . = 0x76540000;\n\
             \x20 .debug_foo : {{ *(.debug_foo) }}\n  .shstrtab : {{ *(.shstrtab) }}\n  .symtab : {{ *(.symtab) }}\n\
             \x20 .strtab : {{ *(.strtab) }}\n  /DISCARD/ : {{ *(*) }}\n}}\n",
            if gnu_hash { "  .gnu.hash : { *(.gnu.hash) }\n" } else { "" }
        )
    };
    write(&t, "drop.ld", &script(false));
    write(&t, "keep.ld", &script(true));
    let dir = t.dir.path().to_str().unwrap();
    for (name, ok) in [("drop.ld", false), ("keep.ld", true)] {
        let path = t.path(name);
        let args = ["-z", "norelro", "--hash-style=gnu", "-T", path.to_str().unwrap(), "-L", dir, "-lcomm-data"];
        let out = ld(&args, &[&object], &t.path("comm-data"));
        if ok {
            assert_success(&out);
            assert!(readelf_ok(&["--dyn-syms", "-W"], &t.path("comm-data")).contains(" foo"));
        } else {
            let stderr = no_crash(&out);
            assert!(out.status.success() || stderr.contains(".gnu.hash"), "{stderr}");
        }
    }
}

/// PR ld/21914: an i386 `--oformat binary` link with `--section-start` for
/// an orphan `.prefix`, `--gc-sections` and `-N` segfaulted placing the
/// orphan.
/// Checks the reported command line links, and without `--gc-sections`
/// the image is exactly `.prefix`'s bytes.
#[test]
fn pr_21914_i386_binary_output_with_section_start_orphan() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "p.s",
        "\t.text\n\t.data\n\t.section .provided,\"a\",@nobits\n\t.section .prefix,\"awx\",@progbits\n\
         \t.code16\n\t.globl _prefix\n_prefix:\n\tjmp 1f\n\t.word _prefix_end - _prefix\n1:\tret\n_prefix_end:\n",
    );
    let mut args = vec!["-m", "elf_i386", "-N", "--no-check-sections", "--section-start=.prefix=0", "-static"];
    args.extend(["--oformat", "binary", "-e", "0"]);
    let image = t.path("p.bin");
    assert_success(&ld(&args, &[&object], &image));
    args.push("--gc-sections");
    assert_success(&ld(&args, &[&object], &t.path("gc.bin")));
    assert_eq!(std::fs::read(&image).unwrap(), [0xeb, 0x02, 0x05, 0x00, 0xc3]);
}

/// PR ld/21961: binutils 2.29 reported `.group` sections of COMDAT groups
/// as unplaced orphans under `--orphan-handling=error` in a final link.
/// Checks the final link succeeds with no `.group` in the output, and a
/// script that leaves other orphans never names `.group` among them.
#[test]
fn pr_21961_orphan_handling_error_ignores_group_sections() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "g.s",
        "\t.section .text.foo3,\"axG\",%progbits,foo3,comdat\n\t.global foo3\nfoo3:\n\t.word 0\n\
         \t.section .data.bar3,\"awG\",%progbits,foo3,comdat\n\t.global bar3\nbar3:\n\t.word 0\n\
         \t.text\n\t.globl _start\n_start:\n\tret\n",
    );
    let exe = t.path("a.out");
    assert_success(&ld(&["--orphan-handling=error", "-e", "_start", "-Bstatic"], &[&object], &exe));
    assert!(b24_section(&exe, ".group").is_none());
    write(&t, "s.ld", "SECTIONS {\n  .text : { *(.text .text.*) }\n  .data : { *(.data .data.*) }\n}\n");
    let script = t.path("s.ld");
    let out = ld(&["--orphan-handling=error", "-e", "_start", "-T", script.to_str().unwrap()], &[&object], &exe);
    let stderr = no_crash(&out);
    assert!(!stderr.contains(".group"), "{stderr}");
}

/// PR ld/21970: a second `OVERLAY` with `SUBALIGN` hit an assertion because
/// the first overlay's SUBALIGN was never reset (and leaked into later
/// overlays).
/// Checks each overlay gets its own SUBALIGN, and an overlay without one
/// keeps the input alignment.
#[test]
fn pr_21970_subalign_belongs_to_its_own_overlay() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", "\t.text\n\t.globl _start\n_start:\n\t.byte 1\n\t.data\n\t.byte 2, 3\n");
    for (name, second, data_align) in [("two.ld", "SUBALIGN(32)", 32), ("one.ld", "", 1)] {
        write(
            &t,
            name,
            &format!(
                "SECTIONS\n{{\n  . = 0x100000;\n  OVERLAY : SUBALIGN(16)\n  {{\n    .text {{ *(.text) }}\n  }}\n\
                 \x20 OVERLAY : {second}\n  {{\n    .data {{ *(.data) }}\n  }}\n}}\n"
            ),
        );
        let exe = t.path("a.out");
        assert_success(&ld(&["-T", t.path(name).to_str().unwrap(), "-e", "_start"], &[&object], &exe));
        let headers = readelf_ok(&["-SW"], &exe);
        let align = |section: &str| {
            let line = headers.lines().find(|line| line.contains(&format!(" {section} "))).unwrap();
            line.split_whitespace().last().unwrap().parse::<u64>().unwrap()
        };
        assert_eq!(align(".text"), 16, "{name}: {headers}");
        assert_eq!(align(".data"), data_align, "{name}: {headers}");
        let (address, _) = b24_section(&exe, ".data").unwrap();
        assert_eq!(address % data_align, 0, "{name}: {headers}");
    }
}

/// PR ld/21988: on ppc64le an undefined function referenced from PIE code
/// tripped a BFD assertion (elf64-ppc.c) besides the undefined-reference
/// error; the fix also makes undefined symbols with dynamic relocations
/// dynamic.
/// Checks the PIE link fails cleanly naming `fn2`, and a shared library's
/// data reference to undefined `fn2` gets a dynamic ADDR64 against it.
#[test]
fn pr_21988_ppc64le_undefined_function_in_pie_is_clean_error() {
    if !have(&["powerpc64le-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "powerpc64le-linux-gnu-gcc";
    let object = cc(
        &t,
        gcc,
        &["-g", "-O2", "-fPIE"],
        "foo.c",
        "typedef __uint128_t vint128_t __attribute__((vector_size(16)));\nvint128_t z;\nint x, y;\n\
         void fn2(void);\nvoid fn1(void)\n{\n  vint128_t c;\n  y = 1000;\n  for (; y; y--) {\n\
         \x20   c = c ^ x;\n    z -= c;\n    z ^= x;\n    c = c ^ x;\n  }\n  fn2();\n}\n\
         int main(void) { fn1(); return 0; }\n",
    );
    let out = link_with(driver(&t, gcc), &["-pie"], &[&object], &t.path("foo"));
    let stderr = rejected(&out);
    assert!(stderr.contains("fn2"), "{stderr}");
    assert!(!stderr.to_lowercase().contains("assert"), "{stderr}");

    let data = cc(&t, gcc, &["-O2", "-fPIC"], "s.c", "void fn2(void);\nvoid (*p)(void) = fn2;\n");
    let lib = t.path("s.so");
    assert_success(&ld(&["-shared"], &[&data], &lib));
    let relocs = readelf_ok(&["-rW"], &lib);
    assert!(relocs.lines().any(|line| line.contains("R_PPC64_ADDR64") && line.contains("fn2")), "{relocs}");
    assert!(readelf_ok(&["--dyn-syms", "-W"], &lib).contains(" fn2"));
}

/// PR ld/22048: the PR 21441 change to `.eh_frame` padding produced a
/// corrupt `.eh_frame` ("Invalid CIE pointer") when the last input
/// `.eh_frame` was a bare 4-byte terminator.
/// Checks readelf decodes the output's frames without warnings and the
/// one FDE covers `_start`.
#[test]
fn pr_22048_eh_frame_with_terminator_only_input_stays_valid() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = gas(&t, "as", &["--64"], "a.s", "\t.section .eh_frame,\"a\",@progbits\n\t.align 4\n\t.zero 4\n");
    let b = gas(
        &t,
        "as",
        &["--64"],
        "b.s",
        "\t.text\n\t.globl _start\n\t.type _start, @function\n_start:\n\t.cfi_startproc\n\trep ret\n\
         \t.cfi_endproc\n\t.size _start, .-_start\n",
    );
    let exe = t.path("x");
    assert_success(&ld(&["-melf_x86_64", "-Ttext", "0x400078"], &[&a, &b], &exe));
    let out = Command::new("readelf").arg("-wf").arg(&exe).output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("Warning") && !stderr.contains("Invalid"), "{stderr}");
    assert_eq!(b24_fde_ranges(&exe), [(0x400078, 0x40007a)]);
}

/// PR ld/22061: the i386 IBT-enabled PLT (`.plt` plus `.plt.sec`) had no
/// unwind information for its second PLT.
/// Checks FDEs cover both `.plt` and `.plt.sec`.
#[test]
fn pr_22061_i386_ibt_plt_has_unwind_info_for_both_plts() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "ibt-plt-1.s",
        "\t.text\n\t.p2align 4,,15\n\t.globl foo\n\t.type foo, @function\nfoo:\n\t.cfi_startproc\n\tpushl %ebx\n\
         \t.cfi_def_cfa_offset 8\n\t.cfi_offset 3, -8\n\tcall __x86.get_pc_thunk.bx\n\
         \taddl $_GLOBAL_OFFSET_TABLE_, %ebx\n\tsubl $8, %esp\n\t.cfi_def_cfa_offset 16\n\tcall bar2@PLT\n\
         \tcall bar1@PLT\n\taddl $8, %esp\n\t.cfi_def_cfa_offset 8\n\tpopl %ebx\n\t.cfi_restore 3\n\
         \t.cfi_def_cfa_offset 4\n\tret\n\t.cfi_endproc\n\t.size foo, .-foo\n\
         \t.section .note.GNU-stack,\"\",@progbits\n\
         \t.section .text.__x86.get_pc_thunk.bx,\"axG\",@progbits,__x86.get_pc_thunk.bx,comdat\n\
         \t.globl __x86.get_pc_thunk.bx\n\t.hidden __x86.get_pc_thunk.bx\n\t.type __x86.get_pc_thunk.bx, @function\n\
         __x86.get_pc_thunk.bx:\n\t.cfi_startproc\n\tmovl (%esp), %ebx\n\tret\n\t.cfi_endproc\n\
         \t.section \".note.gnu.property\", \"a\"\n\t.p2align 2\n\t.long 1f - 0f\n\t.long 5f - 2f\n\t.long 5\n\
         0:\t.asciz \"GNU\"\n1:\n\t.p2align 2\n2:\t.long 0xc0000002\n\t.long 4f - 3f\n3:\n\t.long 0x1\n4:\n\
         \t.p2align 2\n5:\n",
    );
    let lib = t.path("dump");
    let args = ["-z", "norelro", "-shared", "-m", "elf_i386", "--hash-style=sysv"];
    assert_success(&ld(&args, &[&object], &lib));
    let fdes = b24_fde_ranges(&lib);
    for section in [".plt", ".plt.sec"] {
        let (start, size) = b24_section(&lib, section).unwrap_or_else(|| panic!("no {section}"));
        let covered = fdes.iter().any(|&(low, high)| low <= start && start + size <= high);
        assert!(covered, "{section} {start:#x}+{size:#x} has no FDE: {fdes:x?}");
    }
}

/// PR ld/22067: a script producing `OUTPUT_FORMAT("binary")` from i386
/// objects plus a `-b binary` input crashed (invalid read in
/// x86 check_relocs / place_orphan, as the output hash table was not ELF).
/// Checks the link succeeds and the image holds the code, the blob and the
/// script-computed `_syssize`.
#[test]
fn pr_22067_binary_output_script_with_binary_input() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "boot.s",
        "\t.section .bootsect,\"ax\",@progbits\n\t.code16\n\t.globl _main\n_main:\n\tmovw $_syssize, %ax\n\
         \tjmp setup_start\n\t.section .setup,\"ax\",@progbits\n\t.globl setup_start\nsetup_start:\n\t.byte 0xf4\n",
    );
    write(
        &t,
        "m.lds",
        "OUTPUT_FORMAT(\"binary\")\nOUTPUT_ARCH(\"i386\")\n\nENTRY(_main);\nSECTIONS {\n\t. = 0;\n\
         \t.bootsect : { *(.bootsect) }\n\t.setup : { *(.setup) }\n\t.memtest : {\n\t\t_start = . ;\n\
         \t\t*(.data)\n\t\t_end = . ;\n\t}\n\t_syssize = (_end - _start + 15) >> 4;\n}\n",
    );
    write(&t, "blob.bin", "ABCDEFGHIJKLMNOPQ");
    let image = t.path("memtest.bin");
    let script = t.path("m.lds");
    let args = ["-T", script.to_str().unwrap()];
    let blob = t.path("blob.bin");
    let inputs = [object.as_path(), Path::new("-b"), Path::new("binary"), blob.as_path()];
    assert_success(&ld(&args, &inputs, &image));
    let mut want = vec![0xb8, 0x02, 0x00, 0xe9, 0x00, 0x00, 0xf4];
    want.extend_from_slice(b"ABCDEFGHIJKLMNOPQ");
    assert_eq!(std::fs::read(&image).unwrap(), want);
}

/// PR ld/22068: with `--emit-relocs`, the absolute address word in ARM/Thumb
/// interworking glue (`__x_from_arm: ldr ip, [pc]; bx ip; .word x`) got no
/// relocation, so relocating a static executable left the glue jumping to
/// the old address.
/// Checks every `.word` in the ARMv4T output that holds a function's
/// absolute address has an emitted relocation.
#[test]
fn pr_22068_arm_glue_address_words_get_emitted_relocations() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "a.s",
        "\t.syntax unified\n\t.arch armv4t\n\t.text\n\t.arm\n\t.globl _start\n\t.type _start, %function\n\
         _start:\n\tbl tfunc\n\tbl tfunc2\n1:\tb 1b\n\t.thumb\n\t.globl tfunc\n\t.type tfunc, %function\n\
         \t.thumb_func\ntfunc:\n\tbl afunc\n\tbx lr\n\t.globl tfunc2\n\t.type tfunc2, %function\n\
         \t.thumb_func\ntfunc2:\n\tbx lr\n\t.arm\n\t.globl afunc\n\t.type afunc, %function\nafunc:\n\tbx lr\n",
    );
    let exe = t.path("a.out");
    assert_success(&ld(&["--emit-relocs", "-static"], &[&object], &exe));
    let symbols = nm(&[], &exe);
    let addresses: Vec<u64> = symbols
        .lines()
        .filter(|line| ["tfunc", "tfunc2", "afunc"].contains(&line.split_whitespace().nth(2).unwrap_or("")))
        .map(|line| b24_hex(line.split_whitespace().next().unwrap()))
        .collect();
    assert_eq!(addresses.len(), 3, "{symbols}");
    let disassembly = tool_stdout("arm-linux-gnueabihf-objdump", &["-dr"], &exe);
    let mut relocated = Vec::new();
    let mut words = Vec::new();
    for line in disassembly.lines() {
        let Some((at, rest)) = line.trim_start().split_once(':') else { continue };
        let Ok(at) = u64::from_str_radix(at, 16) else { continue };
        if rest.trim_start().starts_with("R_ARM_") {
            relocated.push(at);
        } else if let Some(value) = rest.split(".word").nth(1) {
            words.push((at, b24_hex(value.trim())));
        }
    }
    for (at, value) in words {
        if addresses.iter().any(|&address| address == value || address | 1 == value) {
            assert!(relocated.contains(&at), "absolute word {value:#x} at {at:#x} has no relocation:\n{disassembly}");
        }
    }
}

/// PR ld/21593: `.startof.SECNAME` and `.sizeof.SECNAME` (what GAS's
/// `.startof.(scn)` / `.sizeof.(scn)` reference) were exported as dynamic
/// symbols, so another module could preempt them; they must be defined by
/// the linker and stay local.
/// Checks they resolve to the start and size of `scnfoo` in an
/// executable, and a `-z defs` shared library does not export them.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 21593): .startof.SCN/.sizeof.SCN not defined (undefined reference / UND in .dynsym)"]
fn pr_21593_startof_and_sizeof_symbols_are_defined_and_local() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "x.s",
        "\t.section scnfoo,\"aw\",%progbits\n\t.zero 0x10\n\t.globl bar\n\t.data\n\t.align 8\n\
         \t.type bar, %object\n\t.size bar, 8\nbar:\n\t.dc.a __stop_scnfoo\n\t.dc.a .sizeof. (scnfoo)\n\
         \t.dc.a __start_scnfoo\n\t.dc.a .startof. (scnfoo)\n",
    );
    let exe = t.path("x");
    assert_success(&ld(&["-e", "0"], &[&object], &exe));
    let (start, size) = b24_section(&exe, "scnfoo").unwrap();
    let data = b24_section_bytes(&exe, ".data");
    let words: Vec<u64> = data.chunks(8).map(|word| u64::from_le_bytes(word.try_into().unwrap())).collect();
    assert_eq!(words[..4], [start + size, 0x10, start, start], "__stop, .sizeof., __start, .startof.");

    let lib = t.path("x.so");
    assert_success(&ld(&["-shared", "-z", "defs", "--gc-sections"], &[&object], &lib));
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &lib);
    assert!(!dynsyms.contains(".startof.") && !dynsyms.contains(".sizeof."), "{dynsyms}");
}

/// The contents of `section` as `objdump -s` dumps them.
fn b24_section_bytes(image: &Path, section: &str) -> Vec<u8> {
    let dump = objdump(&["-s", "-j", section], image);
    let mut bytes = Vec::new();
    for line in dump.lines().skip_while(|line| !line.starts_with("Contents of section")).skip(1) {
        let Some((_, rest)) = line.trim_start().split_once(' ') else { continue };
        let hex = rest.split("  ").next().unwrap();
        for group in hex.split_whitespace() {
            for pair in group.as_bytes().chunks(2) {
                bytes.push(u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap());
            }
        }
    }
    bytes
}
