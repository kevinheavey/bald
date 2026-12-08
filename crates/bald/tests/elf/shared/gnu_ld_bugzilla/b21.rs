//! Batch b21: GNU ld PRs 19263-20059.

use super::*;

/// The value of `field` (a hexadecimal number) in `objdump -p` output.
fn b21_pe_field(private: &str, field: &str) -> u64 {
    let line = private.lines().find(|l| l.split_whitespace().next() == Some(field)).expect(field);
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
}

/// PR ld/19263: s390x's 64-bit back end lacked the 31-bit back end's GOTOFF
/// handling, so links using `@GOTOFF` crashed or went wrong.
/// Checks a `.quad var@GOTOFF` (R_390_GOTOFF64) added to the GOT address
/// yields `&var` at run time, in a PIE and a static executable.
#[test]
fn pr_19263_s390x_gotoff64_resolves_to_got_relative_offset() {
    if !have(&["s390x-linux-gnu-gcc", "s390x-linux-gnu-objdump", "qemu-s390x-static"]) {
        return;
    }
    let t = TestDir::new();
    let get = cc(
        &t,
        "s390x-linux-gnu-gcc",
        &[],
        "get.s",
        "\t.text\n\t.globl get\n\t.type get, @function\nget:\n\tlarl %r1, _GLOBAL_OFFSET_TABLE_\n\
         \tlarl %r2, .Loff\n\tlg %r2, 0(%r2)\n\tagr %r2, %r1\n\tbr %r14\n\
         \t.section .rodata\n\t.align 8\n.Loff:\n\t.quad var@GOTOFF\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let relocs = tool_stdout("s390x-linux-gnu-objdump", &["-r"], &get);
    assert!(relocs.contains("R_390_GOTOFF64"), "{relocs}");
    write(
        &t,
        "m.c",
        "#include <stdio.h>\nint var = 7;\nint *get(void);\n\
         int main(void) { int *p = get(); printf(\"%s %d\\n\", p == &var ? \"ok\" : \"bad\", *p); return 0; }\n",
    );
    for (name, flags) in [("pie", &[][..]), ("static", &["-static"][..])] {
        let exe = t.path(name);
        let out = driver(&t, "s390x-linux-gnu-gcc").args(flags).arg("m.c").arg(&get).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let ran = qemu_run("qemu-s390x-static", "/usr/s390x-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "ok 7\n", "{name}: {ran:?}");
    }
}

/// PR ld/19317: `ld -r` of a slim GCC LTO object complained "plugin needed
/// to handle lto object" instead of passing the IR through.
/// Checks the relocatable link keeps the `.gnu.lto_` sections and the result
/// links with `-flto` into a program printing "OK".
#[test]
fn pr_19317_relocatable_link_of_slim_lto_object() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-flto", "-fno-fat-lto-objects"],
        "pr19317.c",
        "#include <stdio.h>\n\nint\nmain ()\n{\n  printf (\"OK\\n\");\n  return 0;\n}\n",
    );
    let partial = t.path("pr19317-r.o");
    let out = ld(&["-r"], &[&object], &partial);
    let stderr = assert_success(&out);
    assert!(!stderr.contains("plugin needed"), "{stderr}");
    let sections = readelf_stdout(&["-SW"], &partial);
    assert!(sections.contains(".gnu.lto_"), "the LTO IR was dropped:\n{sections}");
    let exe = t.path("pr19317");
    assert_success(&link_with(driver(&t, "gcc"), &["-O2", "-flto"], &[&partial], &exe));
    let ran = run(&exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "OK\n");
}

/// PR ld/19368: on ARM, R_ARM_IRELATIVE was not given the IFUNC relocation
/// class, so it was not sorted last in `.rel.dyn`; an IFUNC resolver reading
/// a global through a GLOB_DAT GOT entry ran before that entry was set and
/// crashed. Checks every R_ARM_IRELATIVE follows the other `.rel.dyn`
/// entries and the program runs under qemu.
#[test]
fn pr_19368_arm_irelative_sorted_after_glob_dat() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let lib_object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-O2", "-fPIC"],
        "lib.c",
        "int global = 1;\nstatic int f1(void) { return 21; }\nstatic int f2(void) { return 1; }\n\
         static void *resolve(void) { return global ? (void *)f1 : (void *)f2; }\n\
         __attribute__((visibility(\"hidden\"))) int foo(void) __attribute__((ifunc(\"resolve\")));\n\
         int (*foo_ptr)(void) = foo;\nint call(void) { return foo_ptr() + foo(); }\n",
    );
    let lib = t.path("libifn.so");
    assert_success(&link_with(driver(&t, "arm-linux-gnueabihf-gcc"), &["-shared"], &[&lib_object], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    let dyn_section: Vec<&str> = relocs
        .split("Relocation section")
        .find(|s| s.contains(".rel.dyn"))
        .unwrap()
        .lines()
        .filter(|l| l.contains("R_ARM_"))
        .collect();
    let first_irelative = dyn_section.iter().position(|l| l.contains("R_ARM_IRELATIVE")).expect("no IRELATIVE");
    assert!(
        dyn_section[first_irelative..].iter().all(|l| l.contains("R_ARM_IRELATIVE")),
        "R_ARM_IRELATIVE must come last in .rel.dyn:\n{relocs}"
    );
    assert!(dyn_section.iter().any(|l| l.contains("R_ARM_GLOB_DAT") && l.contains("global")), "{relocs}");
    write(&t, "m.c", "#include <stdio.h>\nint call(void);\nint main(void) { printf(\"%d\\n\", call()); return 0; }\n");
    let exe = t.path("m");
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let out = driver(&t, "arm-linux-gnueabihf-gcc")
        .args(["m.c", "-L.", "-lifn", rpath.as_str(), "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert_success(&out);
    let ran = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "42\n", "{ran:?}");
}

/// PR ld/19539: `HIDDEN (foo = .);` before SECTIONS in a script, referenced
/// by a `.dc.a` in a PIE, crashed ld (IFUNC check without dynamic symbols).
/// Checks x86-64 and i386 links succeed with exactly one RELATIVE relocation.
#[test]
fn pr_19539_script_hidden_symbol_in_pie_relative_reloc() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "pr19539.t", "HIDDEN (foo = .);\n\nSECTIONS\n{\n  . = SIZEOF_HEADERS;\n}\n");
    let script = t.path("pr19539.t");
    let source = "\t.text\n\t.global _start\n_start:\n\t.dc.a 0\n\t.section .prefix,\"a\",%progbits\n\t.dc.a foo\n";
    for (flag, emulation, relative) in
        [("--64", "elf_x86_64", "R_X86_64_RELATIVE"), ("--32", "elf_i386", "R_386_RELATIVE")]
    {
        let object = gas(&t, "as", &[flag], &format!("pr19539{flag}.s"), source);
        let exe = t.path(&format!("pr19539{flag}"));
        let args = ["-pie", "-m", emulation, "-T", script.to_str().unwrap(), "-z", "notext", "--no-warn-rwx-segments"];
        assert_success(&ld(&args, &[&object], &exe));
        let relocs = readelf_stdout(&["-rW"], &exe);
        let entries: Vec<&str> = relocs.lines().filter(|l| l.contains("R_386_") || l.contains("R_X86_64_")).collect();
        assert_eq!(entries.len(), 1, "{relocs}");
        assert!(entries[0].contains(relative), "{relocs}");
    }
}

/// PR ld/19541 (and its duplicate 19540): the reader for MSVC-style short
/// import objects (ILF) skipped IMPORT_DATA members, so DATA imports from
/// such import libraries were missing. Checks a `dllimport` reference to a
/// DATA import links, the import table names it, and no code thunk is made
/// for it (the CODE import beside it gets one).
#[test]
fn pr_19541_pe_short_import_data_symbol() {
    if !have(&["llvm-lib", "x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "foo.def", "LIBRARY foo.dll\nEXPORTS\n  dvar DATA\n  fn\n");
    // llvm-lib writes MSVC-style short import members.
    let mut lib = Command::new("llvm-lib");
    checked(lib.current_dir(t.dir.path()).args(["/def:foo.def", "/machine:x64", "/out:libfoo.a"]));
    let object = cc(
        &t,
        "x86_64-w64-mingw32-gcc",
        &["-O2"],
        "m.c",
        "__declspec(dllimport) extern int dvar;\nint fn(void);\nint use(void) { return dvar + fn(); }\n\
         void start(void) { use(); }\n",
    );
    let exe = t.path("m.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "start"], &[&object, &t.path("libfoo.a")], &exe));
    let private = objdump(&["-p"], &exe);
    let imports = &private[private.find("DLL Name: foo.dll").expect(&private)..];
    let imports = &imports[..imports.find("\n\n").unwrap_or(imports.len())];
    for name in ["dvar", "fn"] {
        assert!(imports.lines().any(|l| l.split_whitespace().last() == Some(name)), "{name}:\n{imports}");
    }
    let symbols = nm(&[], &exe);
    assert!(symbols.lines().any(|l| l.ends_with(" __imp_dvar")), "{symbols}");
    assert!(symbols.lines().any(|l| l.ends_with(" T fn")), "{symbols}");
    assert!(!symbols.lines().any(|l| l.ends_with(" T dvar")), "a DATA import got a code thunk:\n{symbols}");
}

/// PR ld/19531: under `--gc-sections` the PE `.rdata_runtime_pseudo_reloc`
/// section was collected, so auto-imported data was never fixed up at run
/// time. Checks a MinGW program auto-importing a DLL variable keeps a
/// non-empty pseudo-relocation list when linked with `--gc-sections`.
#[test]
fn pr_19531_pe_gc_sections_keeps_runtime_pseudo_relocs() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    cc(&t, "x86_64-w64-mingw32-gcc", &[], "d1.c", "const long testval[2] = {1, 2};\n");
    cc(
        &t,
        "x86_64-w64-mingw32-gcc",
        &[],
        "d2.c",
        "#include <stdio.h>\nextern const long testval[];\n\
         int main(void) { printf(\"%ld %ld\\n\", testval[0], testval[1]); return 0; }\n",
    );
    assert_success(&mingw_link(
        &t,
        "x86_64-w64-mingw32-gcc",
        &["-shared", "d1.o", "-Wl,--out-implib,libd1.dll.a"],
        &t.path("d1.dll"),
    ));
    let exe = t.path("d2.exe");
    assert_success(&mingw_link(&t, "x86_64-w64-mingw32-gcc", &["d2.o", "libd1.dll.a", "-Wl,--gc-sections"], &exe));
    let symbols = nm(&[], &exe);
    let value = |name: &str| {
        let line = symbols.lines().find(|l| l.ends_with(&format!(" {name}"))).unwrap_or_else(|| panic!("{symbols}"));
        u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
    };
    let (start, end) = (value("__RUNTIME_PSEUDO_RELOC_LIST__"), value("__RUNTIME_PSEUDO_RELOC_LIST_END__"));
    assert!(end > start, "the runtime pseudo-relocation list was discarded:\n{symbols}");
}

/// PR ld/19572: `-Ttext-segment 0xffffffff80000000` was accepted for a
/// 32-bit ELF output and the addresses were silently truncated.
/// Checks the i386 link is refused with an ordinary diagnostic.
#[test]
fn pr_19572_i386_text_segment_beyond_32_bits_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--32"], "x.s", ".globl _start\n_start:\n mov $_start,%eax\n mov _start,%eax\n");
    let out = ld(&["-Ttext-segment", "0xffffffff80000000", "-m", "elf_i386"], &[&object], &t.path("x"));
    rejected(&out);
    assert!(!t.path("x").exists(), "no output may be left behind");
}

/// PR ld/19601: on i386 the GOT offset's "initialized" low bit, set while
/// processing R_386_GOT32, was not masked off for a later R_386_GOT32X, which
/// then read its GOT entry at offset -3 instead of -4.
/// Checks R_386_GOT32X, R_386_GOT32, R_386_GOT32X loads of one imported
/// variable (in that order) all read its value.
#[test]
fn pr_19601_i386_got32x_after_got32_same_got_entry() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let probe = t.path("probe.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    if !link_with(driver(&t, "gcc"), &["-m32"], &[&probe], &t.path("probe")).status.success() {
        eprintln!("skipping: no i386 C library");
        return;
    }
    let lib_object = cc(&t, "gcc", &["-m32", "-O2", "-fPIC"], "lib.c", "int bar = 42;\n");
    let lib = t.path("libbar.so");
    assert_success(&link_with(driver(&t, "gcc"), &["-m32", "-shared"], &[&lib_object], &lib));
    let mut objects = vec![cc(
        &t,
        "gcc",
        &["-m32", "-O2", "-fPIC"],
        "m.c",
        "#include <stdio.h>\nint get1(void), get2(void), get3(void);\n\
         int main(void) { printf(\"%d %d %d\\n\", get1(), get2(), get3()); return 0; }\n",
    )];
    for (i, relax) in [(1, "yes"), (2, "no"), (3, "yes")] {
        let relax = format!("-Wa,-mrelax-relocations={relax}");
        let flags = ["-m32", "-O2", "-fPIC", relax.as_str()];
        let source = format!("extern int bar;\nint get{i}(void) {{ return bar; }}\n");
        objects.push(cc(&t, "gcc", &flags, &format!("g{i}.c"), &source));
    }
    let relocs = objdump(&["-r"], &objects[2]);
    assert!(relocs.contains("R_386_GOT32 "), "{relocs}");
    let relocs = objdump(&["-r"], &objects[3]);
    assert!(relocs.contains("R_386_GOT32X"), "{relocs}");
    let mut inputs: Vec<&Path> = objects.iter().map(PathBuf::as_path).collect();
    inputs.push(lib.as_path());
    let exe = t.path("x");
    assert_success(&link_with(driver(&t, "gcc"), &["-m32"], &inputs, &exe));
    let ran = run_with_library_path(&exe, t.dir.path());
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "42 42 42\n", "{ran:?}");
}

/// PR ld/19698: a script assignment `"foo@VERS.1" = foo;` in a shared
/// library with a version script lost the old version, so programs bound to
/// foo@VERS.1 failed at run time ("symbol ... version ... not defined").
/// Checks `.dynsym` has both `foo@VERS.1` and `foo@@VERS.2` as functions.
#[test]
fn pr_19698_script_defined_old_symbol_version_kept() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "pr19698.s", "\t.text\n\t.globl\tfoo\n\t.type\tfoo, %function\nfoo:\n\t.byte 0\n");
    let script = "\"foo@VERS.1\" = foo;\n\nVERSION {\nVERS.2 {\n  global:\n    foo;\n};\n\nVERS.1 {\n};\n}\n";
    write(&t, "pr19698.t", script);
    let lib = t.path("pr19698.so");
    assert_success(&ld(&["-shared"], &[&t.path("pr19698.t"), &object], &lib));
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    for name in ["foo@VERS.1", "foo@@VERS.2"] {
        assert!(
            dynsym.lines().any(|l| l.contains(" FUNC ") && l.split_whitespace().last() == Some(name)),
            "{name} missing:\n{dynsym}"
        );
    }
}

/// PR ld/19803: `--gc-sections` broke exporting variables from a PE DLL;
/// the exported data was collected and importers read garbage.
/// Checks the DLL exports `testval` and the export's RVA holds {1, 2}.
#[test]
fn pr_19803_pe_dll_gc_sections_keeps_exported_data() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    cc(&t, "x86_64-w64-mingw32-gcc", &[], "d1.c", "const long testval[2] = {1, 2};\n");
    let dll = t.path("d1a.dll");
    let args = ["-shared", "d1.o", "-Wl,--out-implib,d1a.dll.a", "-Wl,--gc-sections"];
    assert_success(&mingw_link(&t, "x86_64-w64-mingw32-gcc", &args, &dll));
    let private = objdump(&["-p"], &dll);
    let names = &private[private.find("[Ordinal/Name Pointer] Table").expect(&private)..];
    assert!(names.lines().any(|l| l.trim().ends_with("] testval")), "{names}");
    let exports = &private[private.find("Export Address Table -- Ordinal Base").unwrap()..];
    let entry = exports.lines().find(|l| l.contains("Export RVA")).expect(exports);
    let rva = u64::from_str_radix(entry.split_whitespace().rev().nth(2).unwrap(), 16).unwrap();
    let address = b21_pe_field(&private, "ImageBase") + rva;
    let (start, stop) = (format!("--start-address={address:#x}"), format!("--stop-address={:#x}", address + 8));
    let dump = objdump(&["-s", start.as_str(), stop.as_str()], &dll);
    assert!(dump.contains("01000000 02000000"), "{dump}");
}

/// PR ld/19878: with only uncommonly named sections, PE BaseOfCode was
/// computed from an uninitialized value and came out as e.g. 0xffc00000.
/// Checks BaseOfCode lies inside the image and covers the entry point.
#[test]
fn pr_19878_pe_base_of_code_with_uncommon_section_names() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "u.s",
        ".section .mycode,\"xr\"\n.globl start\nstart: ret\n.section .mydata,\"dw\"\n.long 1\n",
    );
    let exe = t.path("u.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "start"], &[&object], &exe));
    let private = objdump(&["-p"], &exe);
    let base = b21_pe_field(&private, "BaseOfCode");
    let size = b21_pe_field(&private, "SizeOfCode");
    let entry = b21_pe_field(&private, "AddressOfEntryPoint");
    assert!(base < b21_pe_field(&private, "SizeOfImage"), "{private}");
    assert!(base <= entry && entry < base + size, "{private}");
}

/// PR ld/19886: an `--as-needed` library that nothing needed still pulled in
/// its own dependencies (`libc.so.6` brought in `ld-linux-x86-64.so.2`).
/// Checks neither as-needed library becomes DT_NEEDED, for the report's
/// libc/ld.so command and for a self-contained library chain.
#[test]
fn pr_19886_as_needed_dependency_of_unneeded_library_dropped() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let fpic = ["-fPIC"];
    let r = cc(&t, "gcc", &fpic, "r.c", "int rtld_sym(void) { return 1; }\n");
    let c = cc(&t, "gcc", &fpic, "c.c", "int rtld_sym(void);\nint cfree_(void) { return rtld_sym(); }\n");
    let f = cc(&t, "gcc", &fpic, "f.c", "int cfree_(void);\nint f(void) { return cfree_(); }\n");
    let b = cc(&t, "gcc", &fpic, "b.c", "int b(void) { return 0; }\n");
    let (rtld, libc, libf) = (t.path("librtld.so"), t.path("libcc.so"), t.path("libf.so"));
    assert_success(&ld(&["-shared", "-soname", "librtld.so"], &[&r], &rtld));
    assert_success(&ld(&["-shared", "-soname", "libcc.so"], &[&c, &rtld], &libc));
    assert_success(&ld(&["-shared", "-soname", "libf.so"], &[&f, &libc], &libf));
    let dir = t.dir.path().to_str().unwrap();
    let out = t.path("libb.so");
    let synthetic = gnu()
        .args(["-shared", "-o"])
        .arg(&out)
        .arg(&b)
        .args(["-L", dir, "-lf", "--as-needed"])
        .arg(&libc)
        .arg(&rtld)
        .output()
        .unwrap();
    assert_success(&synthetic);
    let dynamic = readelf_stdout(&["-dW"], &out);
    let needed: Vec<&str> = dynamic.lines().filter(|l| l.contains("(NEEDED)")).collect();
    assert_eq!(needed.len(), 1, "{dynamic}");
    assert!(needed[0].contains("[libf.so]"), "{dynamic}");

    let (system_libc, system_ldso) = ("/lib/x86_64-linux-gnu/libc.so.6", "/lib64/ld-linux-x86-64.so.2");
    if !Path::new(system_libc).exists() || !Path::new(system_ldso).exists() {
        eprintln!("skipping the libc.so.6 variant: no {system_libc} or {system_ldso}");
        return;
    }
    let g = cc(&t, "gcc", &fpic, "g.c", "#include <stdlib.h>\nvoid g(void *p) { free(p); }\n");
    let libg = t.path("libg.so");
    assert_success(&ld(&["-shared", "-soname", "libg.so"], &[&g, Path::new(system_libc)], &libg));
    let out = t.path("libb2.so");
    let report = gnu()
        .args(["-shared", "-o"])
        .arg(&out)
        .arg(&b)
        .args(["-L", dir, "-lg", "--as-needed", system_libc, system_ldso])
        .output()
        .unwrap();
    assert_success(&report);
    let dynamic = readelf_stdout(&["-dW"], &out);
    assert!(!dynamic.contains("ld-linux"), "{dynamic}");
    assert!(!dynamic.contains("[libc.so.6]"), "{dynamic}");
}

/// PR ld/19962: `-z nocopyreloc` had no effect on ARM (and AArch64): a data
/// reference to a shared library's object still got a COPY relocation.
/// Checks a writable word naming the object becomes a symbolic ABS
/// relocation, and that a read-only reference never yields a COPY: Bald
/// either links without one or refuses with a clean diagnostic.
#[test]
fn pr_19962_arm_aarch64_nocopyreloc_makes_no_copy_reloc() {
    let cases = [
        ("arm-linux-gnueabihf-as", "R_ARM_", ".long", 4, "bkpt", "R_ARM_ABS32"),
        ("aarch64-linux-gnu-as", "R_AARCH64_", ".quad", 8, "ret", "R_AARCH64_ABS64"),
    ];
    for (assembler, prefix, word, size, insn, absolute) in cases {
        if !have(&[assembler]) {
            continue;
        }
        let t = TestDir::new();
        let lib_object = gas(
            &t,
            assembler,
            &[],
            "libdata.s",
            &format!(
                "\t.data\n\t.globl data_object\n\t.type data_object, %object\n\t.size data_object, {size}\n\
                 data_object:\n\t{word} 123\n"
            ),
        );
        let lib = t.path("libdata.so");
        assert_success(&ld(&["-shared", "-soname", "libdata.so"], &[&lib_object], &lib));
        for (section, writable) in [(".data", true), (".section .rodata,\"a\",%progbits", false)] {
            let object = gas(
                &t,
                assembler,
                &[],
                &format!("ref{writable}.s"),
                &format!(
                    "\t.globl _start\n\t.p2align 4\n_start:\n\t{insn}\n\t{section}\nobject_reference:\n\
                     \t{word} data_object\n"
                ),
            );
            let exe = t.path(&format!("ref{writable}"));
            let out = ld(&["-z", "nocopyreloc"], &[&object, &lib], &exe);
            if !writable && !out.status.success() {
                rejected(&out);
                continue;
            }
            assert_success(&out);
            let relocs = readelf_stdout(&["-rW"], &exe);
            assert!(!relocs.contains(&format!("{prefix}COPY")), "{assembler} {section}:\n{relocs}");
            if writable {
                assert!(
                    relocs.lines().any(|l| l.contains(absolute) && l.contains("data_object")),
                    "{assembler}:\n{relocs}"
                );
            }
        }
    }
}

/// PR ld/20026: a script line such as `a*b = 0;` was rejected when given
/// with `-T` but silently accepted through `INCLUDE`.
/// Checks the invalid script is refused the same way both ways, and that a
/// valid assignment through `INCLUDE` defines its symbol.
#[test]
fn pr_20026_included_script_parsed_like_direct_script() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "x.s", "");
    write(&t, "s.ld", "SECTIONS {\n    a*b = 0;\n    =1  = 0;\n}\n");
    write(&t, "t.ld", "INCLUDE \"s.ld\"\n");
    write(&t, "ok.ld", "SECTIONS {\n    ab = 0x1234;\n}\n");
    write(&t, "tok.ld", "INCLUDE \"ok.ld\"\n");
    for script in ["s.ld", "t.ld"] {
        let out = gnu().current_dir(t.dir.path()).args(["-T", script, "-o", "out"]).arg(&object).output().unwrap();
        rejected(&out);
    }
    let out = gnu().current_dir(t.dir.path()).args(["-T", "tok.ld", "-o", "ok"]).arg(&object).output().unwrap();
    assert_success(&out);
    let symbols = nm(&[], &t.path("ok"));
    assert!(symbols.lines().any(|l| l.starts_with("0000000000001234") && l.ends_with(" ab")), "{symbols}");
}

/// PR ld/20030: `--fix-stm32l4xx-629360` made veneers only for VLDM/VPOP of
/// single-precision registers, not for the same transfers written with
/// double-precision registers (more than 8 words).
/// Checks each D-register VLDMIA, VLDMIA!, VPOP and VLDMDB! site becomes a
/// branch to a veneer and the program still loads the right words.
#[test]
fn pr_20030_stm32l4xx_double_precision_vldm_veneers() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objdump", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "dp.s",
        "\t.syntax unified\n\t.arch armv7-a\n\t.fpu vfpv3-d16\n\t.thumb\n\t.text\n\t.globl _start\n\
         \t.type _start, %function\n\t.thumb_func\n_start:\n\tldr r3, =words\n\tmov r0, r3\n\
         \t.globl s1\ns1:\tvldmia r0, {d1-d15}\n\tvmov r1, r2, d15\n\tcmp r1, #28\n\tbne bad\n\
         \tcmp r2, #29\n\tbne bad\n\tcmp r0, r3\n\tbne bad\n\
         \t.globl s2\ns2:\tvldmia r0!, {d5-d15}\n\tvmov r1, r2, d5\n\tcmp r2, #1\n\tbne bad\n\
         \tvmov r1, r2, d15\n\tcmp r1, #20\n\tbne bad\n\tsub r1, r0, r3\n\tcmp r1, #88\n\tbne bad\n\
         \tmov r8, sp\n\tmov sp, r3\n\
         \t.globl s3\ns3:\tvpop {d1-d5}\n\tvmov r1, r2, d5\n\tsub r4, sp, r3\n\tmov sp, r8\n\
         \tcmp r2, #9\n\tbne bad\n\tcmp r4, #40\n\tbne bad\n\tldr r0, =words_end\n\
         \t.globl s4\ns4:\tvldmdb r0!, {d1-d15}\n\tvmov r1, r2, d1\n\tcmp r1, #2\n\tbne bad\n\
         \tvmov r1, r2, d15\n\tcmp r2, #31\n\tbne bad\n\tsub r1, r0, r3\n\tcmp r1, #8\n\tbne bad\n\
         \tmovs r0, #42\n\tmovs r7, #1\n\tsvc #0\nbad:\tmovs r0, #1\n\tmovs r7, #1\n\tsvc #0\n\t.ltorg\n\
         \t.data\n\t.balign 8\nwords:\n\t.irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,\
         24,25,26,27,28,29,30,31\n\t.word \\n\n\t.endr\nwords_end:\n\t.section .note.GNU-stack,\"\",%progbits\n",
    );
    for flag in ["--fix-stm32l4xx-629360", "--fix-stm32l4xx-629360=all"] {
        let exe = t.path("dp");
        assert_success(&ld(&[flag], &[&object], &exe));
        let code = tool_stdout("arm-linux-gnueabihf-objdump", &["-d"], &exe);
        for site in ["s1", "s2", "s3", "s4"] {
            let header = format!("<{site}>:");
            let first = code.lines().skip_while(|l| !l.ends_with(&header)).nth(1).unwrap_or_else(|| panic!("{code}"));
            assert!(first.contains("\tb.w\t"), "{flag}: {site} was not moved to a veneer: {first}");
        }
        let ran = Command::new("qemu-arm-static").arg(&exe).output().unwrap();
        assert_eq!(ran.status.code(), Some(42), "{flag}: {ran:?}");
    }
}
