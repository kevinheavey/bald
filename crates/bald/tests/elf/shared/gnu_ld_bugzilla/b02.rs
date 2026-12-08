//! Batch b02: GNU ld PRs 360-850.

use super::*;

/// `(address, file offset, size)` of section `name` in `readelf -SW` output.
fn b02_section(sections: &str, name: &str) -> (u64, u64, u64) {
    let line = sections
        .lines()
        .filter_map(|l| l.split_once(']').map(|(_, rest)| rest))
        .find(|rest| rest.split_whitespace().next() == Some(name))
        .unwrap_or_else(|| panic!("no {name} in:\n{sections}"));
    let fields: Vec<_> = line.split_whitespace().collect();
    let hex = |s: &str| u64::from_str_radix(s, 16).unwrap();
    (hex(fields[2]), hex(fields[3]), hex(fields[4]))
}

/// The value of the `.symtab` symbol `name` in `readelf -sW` output.
fn b02_symbol(symbols: &str, name: &str) -> u64 {
    let fields: Vec<_> = symbols
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|f| f.len() >= 8 && f[7] == name)
        .unwrap_or_else(|| panic!("no {name} in:\n{symbols}"));
    u64::from_str_radix(fields[1], 16).unwrap()
}

/// The `ImageBase` of a PE image, from `objdump -p`.
fn b02_image_base(image: &Path) -> u64 {
    let header = objdump(&["-p"], image);
    let line = header.lines().find(|l| l.split_whitespace().next() == Some("ImageBase"));
    let line = line.unwrap_or_else(|| panic!("no ImageBase in:\n{header}"));
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
}

/// PR ld/389: `ld -q` wrote garbage relocation records (an unrecognized type
/// and a bad symbol index) into the output.
/// Checks `-q` keeps `a: .long a` as one absolute relocation at `a` whose
/// symbol resolves to `a`, on x86-64 and on SH-4 (the reporter's target).
#[test]
fn pr_389_emit_relocs_writes_valid_records() {
    let t = TestDir::new();
    let mut targets = Vec::new();
    if elf_x86_64_host() {
        targets.push(("as", "elf_x86_64", "R_X86_64_32"));
    }
    if have(&["sh4-linux-gnu-as"]) {
        targets.push(("sh4-linux-gnu-as", "shlelf_linux", "R_SH_DIR32"));
    }
    for (assembler, emulation, reloc) in targets {
        let object = gas(&t, assembler, &[], &format!("{emulation}.s"), "\t.globl _start\n_start:\na:\t.long a\n");
        let exe = t.path(emulation);
        assert_success(&ld(&["-m", emulation, "-q"], &[&object], &exe));
        let relocs = readelf_stdout(&["-rW"], &exe);
        assert!(!relocs.contains("bad symbol") && !relocs.contains("unrecognized"), "{relocs}");
        let a = b02_symbol(&readelf_stdout(&["-sW"], &exe), "a");
        let records: Vec<Vec<_>> = relocs
            .lines()
            .filter(|l| l.contains(reloc))
            .map(|l| l.split_whitespace().map(str::to_owned).collect())
            .collect();
        assert_eq!(records.len(), 1, "{emulation}: {relocs}");
        let fields = &records[0];
        assert_eq!(u64::from_str_radix(&fields[0], 16).unwrap(), a, "{emulation}: {relocs}");
        assert_eq!(u64::from_str_radix(&fields[3], 16).unwrap(), a, "{emulation}: {relocs}");
        assert!(matches!(fields[4].as_str(), ".text" | "a" | "_start"), "{emulation}: {relocs}");
    }
}

/// PR ld/414: a non-TLS reference to a symbol that a shared library defines
/// as thread-local (`extern int errno` against NPTL's TLS `errno`) crashed
/// ld with an assertion failure.
/// Checks the link fails with the "mismatches non-TLS reference" diagnostic
/// on x86-64 and i386.
#[test]
fn pr_414_non_tls_reference_to_shared_tls_definition_is_diagnosed() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let tls = "\t.section .tdata,\"awT\",@progbits\n\t.globl errno_v\n\t.type errno_v,@object\n\t.size errno_v,4\n\
               errno_v:\t.long 3\n";
    let targets = [("elf_x86_64", "--64", "movl errno_v(%rip), %eax"), ("elf_i386", "--32", "movl errno_v, %eax")];
    for (emulation, flag, load) in targets {
        let lib_object = gas(&t, "as", &[flag], &format!("foo_{emulation}.s"), tls);
        let lib = t.path(&format!("libfoo_{emulation}.so"));
        assert_success(&ld(&["-m", emulation, "-shared"], &[&lib_object], &lib));
        let main =
            gas(&t, "as", &[flag], &format!("x_{emulation}.s"), &format!("\t.globl _start\n_start:\t{load}\n\tret\n"));
        let out = ld(&["-m", emulation], &[&main, &lib], &t.path(&format!("x_{emulation}")));
        let stderr = rejected(&out);
        assert!(stderr.contains("errno_v") && stderr.contains("mismatches non-TLS reference"), "{emulation}: {stderr}");
    }
}

/// PR ld/418: for an `.eh_frame` CIE whose LSDA encoding is
/// `DW_EH_PE_udata4` (0x03), a shared link rewrote the encoding to
/// pc-relative (0x13) without the value matching it, so
/// `_Unwind_GetLanguageSpecificData` returned the wrong address.
/// Checks the i386 shared library's LSDA field still decodes to the LSDA:
/// either absolute with a RELATIVE dynamic relocation, or pc-relative.
#[test]
fn pr_418_udata4_lsda_in_shared_library_decodes_to_the_lsda() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "t.s",
        "\t.text\n\t.globl f\n\t.type f,@function\nf:\n\t.cfi_startproc\n\t.cfi_lsda 0x3, lsda\n\tnop\n\tret\n\
         \t.cfi_endproc\n\t.size f, .-f\n\t.section .gcc_except_table,\"a\",@progbits\nlsda:\t.long 0x12345678\n",
    );
    let lib = t.path("t.so");
    let out = ld(&["-m", "elf_i386", "-shared", "-z", "notext"], &[&object], &lib);
    if !out.status.success() {
        // An absolute .eh_frame pointer in PIC output may be refused outright.
        rejected(&out);
        return;
    }
    let sections = readelf_stdout(&["-SW"], &lib);
    let (eh_frame, eh_offset, _) = b02_section(&sections, ".eh_frame");
    let (lsda, _, _) = b02_section(&sections, ".gcc_except_table");
    let frames = readelf_stdout(&["--debug-dump=frames"], &lib);
    let cie_data = frames.lines().find_map(|l| l.trim().strip_prefix("Augmentation data:"));
    let encoding = cie_data.and_then(|d| d.split_whitespace().next()).unwrap_or_else(|| panic!("{frames}"));
    let fde = frames.lines().find(|l| l.contains(" FDE ")).unwrap_or_else(|| panic!("{frames}"));
    let fde = u64::from_str_radix(fde.split_whitespace().next().unwrap(), 16).unwrap();
    // length, CIE pointer, pcrel sdata4 pc_begin, pc_range, augmentation length.
    let field = eh_frame + fde + 17;
    let bytes = std::fs::read(&lib).unwrap();
    let at = (eh_offset + fde + 17) as usize;
    let value = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    match u8::from_str_radix(encoding, 16).unwrap() {
        0x03 => {
            assert_eq!(u64::from(value), lsda, "{frames}");
            let relocs = readelf_stdout(&["-rW"], &lib);
            let relative = relocs.lines().any(|l| {
                l.contains("R_386_RELATIVE")
                    && l.split_whitespace().next().is_some_and(|o| u64::from_str_radix(o, 16) == Ok(field))
            });
            assert!(relative, "no RELATIVE relocation at the LSDA field {field:#x}:\n{relocs}");
        }
        0x13 => assert_eq!(field.wrapping_add(u64::from(value)) & 0xffff_ffff, lsda, "{frames}"),
        other => panic!("unexpected LSDA encoding {other:#x}:\n{frames}"),
    }
}

/// PR ld/437: naming an executable as a link input (`gcc run hello.c`, a
/// typo for `-o run`) crashed ld in `elf_link_sort_relocs`.
/// Checks Bald refuses a PIE and a non-PIE executable input with an ordinary
/// diagnostic.
#[test]
fn pr_437_executable_as_link_input_is_refused() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let hello = "#include <stdio.h>\nint main(void) { printf(\"hello world\\n\"); return 0; }\n";
    write(&t, "hello.c", hello);
    let hello_c = t.path("hello.c");
    let object = cc(&t, "gcc", &[], "hello2.c", hello);
    for (name, flags) in [("run_pie", &["-pie"][..]), ("run_nopie", &["-no-pie"][..])] {
        let run = t.path(name);
        assert_success(&link_with(driver(&t, "gcc"), flags, &[&hello_c], &run));
        let out = link_with(driver(&t, "gcc"), flags, &[&run, &object], &t.path(&format!("{name}.out")));
        rejected(&out);
    }
}

/// PR ld/459: a shared library named in a linker script (`libbar.so` holding
/// `GROUP (libfoo.so bar.o)`) was refused as an "attempted static link of
/// dynamic object" when the command line ended in `-Bstatic`.
/// Checks the link succeeds and the program runs through `libfoo.so`.
#[test]
fn pr_459_script_named_shared_library_before_trailing_bstatic() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let foo = gas(&t, "as", &[], "foo.s", "\t.globl foo\n\t.type foo,@function\nfoo:\tmovl $3, %eax\n\tret\n");
    let libfoo = t.path("libfoo.so");
    assert_success(&ld(&["-shared", "-soname", "libfoo.so"], &[&foo], &libfoo));
    gas(&t, "as", &[], "bar.s", "\t.globl bar\nbar:\tcall foo@PLT\n\taddl $4, %eax\n\tret\n");
    write(&t, "libbar.so", "GROUP (libfoo.so bar.o)\n");
    let start = gas(
        &t,
        "as",
        &[],
        "x.s",
        "\t.globl _start\n_start:\tcall bar\n\tmovl %eax, %edi\n\tmovl $60, %eax\n\tsyscall\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let exe = t.path("x");
    let dir = t.dir.path().to_str().unwrap();
    let mut command = gnu();
    command.current_dir(dir);
    let args = ["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-rpath", dir, "-L", dir];
    let out = link_with(command, &args, &[&start, Path::new("-lbar"), Path::new("-Bstatic")], &exe);
    assert_success(&out);
    assert!(readelf_stdout(&["-dW"], &exe).contains("[libfoo.so]"));
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(7));
}

/// PR ld/477: linking an i386 object into an x86-64 executable hit an
/// internal error in `bfd_generic_get_relocated_section_contents`.
/// Checks the link is refused with an ordinary diagnostic naming the object.
#[test]
fn pr_477_i386_object_in_x86_64_link_is_refused() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let start = gas(&t, "as", &[], "s.s", "\t.globl _start\n_start:\tcall f\n\t.globl g\ng:\tret\n");
    let i386 =
        gas(&t, "as", &["--32"], "a32.s", "\t.data\n\t.globl v\nv:\t.long v\n\t.text\n\t.globl f\nf:\tcall g\n\tret\n");
    let stderr = rejected(&ld(&[], &[&start, &i386], &t.path("out")));
    assert!(stderr.contains("a32.o"), "{stderr}");
}

/// PR ld/583 (and PR ld/582 for 32-bit SPARC): building the `ld-elfvers`
/// shared libraries from `-fpic` SPARC code hit an assertion and "probably
/// compiled without -fPIC?" (a versioned import, a weak undefined call).
/// Checks the sparc64 libraries link and the program prints `show_foo`'s
/// default version (1003) under qemu.
#[test]
fn pr_583_sparc64_versioned_pic_shared_libraries() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "vers1.c",
        "int bar(void) { return 3; }\nint hide_old_foo(void) { return 10 + bar(); }\n\
         int hide_new_foo(void) { return 1000 + bar(); }\n__asm__(\".symver hide_old_foo,show_foo@VERS_1.1\");\n\
         __asm__(\".symver hide_new_foo,show_foo@@VERS_2.0\");\n",
    );
    write(&t, "vers1.map", "VERS_1.1 { global: bar; local: *; };\nVERS_2.0 {} VERS_1.1;\n");
    write(
        &t,
        "vers2.c",
        "extern int show_foo(void);\n#pragma weak foo\nextern void foo(void);\n\
         int show_xyzzy(void) { if (foo) foo(); return show_foo(); }\n",
    );
    write(&t, "vers2.map", "VERS_XXX_1.1 { show_xyzzy; };\n");
    write(
        &t,
        "main.c",
        "#include <stdio.h>\nextern int show_xyzzy(void);\n\
         int main(void) { printf(\"%d\\n\", show_xyzzy()); return 0; }\n",
    );
    let gcc = "sparc64-linux-gnu-gcc";
    let vers1 = t.path("libvers1.so");
    let args = ["-fpic", "-shared", "-Wl,-soname,libvers1.so", "-Wl,--version-script=vers1.map"];
    assert_success(&link_with(driver(&t, gcc), &args, &[Path::new("vers1.c")], &vers1));
    let vers2 = t.path("libvers2.so");
    let args =
        ["-fpic", "-shared", "-Wl,-soname,libvers2.so", "-Wl,--no-undefined-version", "-Wl,--version-script=vers2.map"];
    assert_success(&link_with(driver(&t, gcc), &args, &[Path::new("vers2.c"), &vers1], &vers2));
    let exe = t.path("main");
    assert_success(&link_with(driver(&t, gcc), &[], &[Path::new("main.c"), &vers2, &vers1], &exe));
    let result = Command::new("qemu-sparc64-static")
        .args(["-L", "/usr/sparc64-linux-gnu", "-E"])
        .arg(format!("LD_LIBRARY_PATH={}", t.dir.path().display()))
        .arg(&exe)
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&result.stdout), "1003\n", "{result:?}");
}

/// PR ld/584: an `R_X86_64_PC32` call to a protected function was refused
/// in a shared library ("can not be used when making a shared object;
/// recompile with -fPIC"); it binds locally and needs no dynamic relocation.
/// Checks the library links with the call resolved to `foo` and a program
/// calling through it gets `foo`'s result.
#[test]
fn pr_584_pc32_call_to_protected_function_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "protected.s",
        "\t.text\n\t.globl foo\n\t.protected foo\n\t.type foo,@function\nfoo:\tmovl $42, %eax\n\tret\n\
         \t.globl bar\n\t.type bar,@function\nbar:\t.byte 0xe8\n\t.reloc ., R_X86_64_PC32, foo-4\n\t.long 0\n\tret\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    assert!(objdump(&["-r"], &object).contains("R_X86_64_PC32     foo"));
    let lib = t.path("libprot.so");
    assert_success(&ld(&["-shared"], &[&object], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(!relocs.contains(" foo"), "{relocs}");
    let disassembly = objdump(&["-d"], &lib);
    let bar = disassembly.split("<bar>:").nth(1).unwrap_or_else(|| panic!("{disassembly}"));
    assert!(bar.lines().nth(1).is_some_and(|l| l.contains("call") && l.contains("<foo>")), "{disassembly}");
    let main = t.path("main.c");
    std::fs::write(&main, "int bar(void);\nint main(void) { return bar(); }\n").unwrap();
    let exe = t.path("main");
    let dir = t.dir.path().to_str().unwrap();
    assert_success(&link_with(driver(&t, "gcc"), &["-L", dir], &[&main, Path::new("-lprot")], &exe));
    assert_eq!(run_with_library_path(&exe, dir).status.code(), Some(42));
}

/// PR ld/594: a non-allocated section placed in a `PT_NOTE` segment by
/// `PHDRS` got `p_filesz` 0 and `p_memsz` 3 (the reverse of right), and
/// later a `p_offset` of 0 instead of the section's file offset.
/// Checks the NOTE segment has the section's offset, `p_filesz` 3,
/// `p_memsz` 0, and covers the bytes 0 1 42.
#[test]
fn pr_594_non_alloc_section_in_pt_note_segment() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "notedata.s",
        "\t.section notedata\n\t.byte 0\n\t.byte 1\n\t.byte 42\n\t.text\n\t.globl _start\n_start:\tret\n",
    );
    let script = t.path("test.ld");
    std::fs::write(
        &script,
        "PHDRS\n{\n  note PT_NOTE ;\n  prog PT_LOAD ;\n}\nSECTIONS\n{\n  notedata : { *(notedata) } :note\n\
         .text 0x10000 : { *(.data .text .bss) } :prog\n}\n",
    )
    .unwrap();
    let exe = t.path("test2");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &exe));
    let (_, offset, size) = b02_section(&readelf_stdout(&["-SW"], &exe), "notedata");
    assert_eq!(size, 3);
    let headers = readelf_stdout(&["-lW"], &exe);
    let note: Vec<_> = headers
        .lines()
        .find(|l| l.trim_start().starts_with("NOTE "))
        .unwrap_or_else(|| panic!("{headers}"))
        .split_whitespace()
        .collect();
    let hex = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap();
    assert_eq!((hex(note[1]), hex(note[4]), hex(note[5])), (offset, 3, 0), "{headers}");
    let bytes = std::fs::read(&exe).unwrap();
    assert_eq!(&bytes[offset as usize..offset as usize + 3], &[0, 1, 42]);
}

/// PR ld/609: `--fatal-warnings` treated every informational message
/// (`--verbose`, `--trace`) as a warning, so no output was written (with
/// "link errors found, deleting executable" under `--trace`).
/// Checks such links succeed and write the output, while a real warning
/// still fails the link.
#[test]
fn pr_609_fatal_warnings_ignores_informational_output() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let main = gas(
        &t,
        "as",
        &[],
        "m.s",
        "\t.globl _start\n_start:\tcall foo\n\tret\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let plain = gas(&t, "as", &[], "f.s", "\t.globl foo\nfoo:\tret\n\t.section .note.GNU-stack,\"\",@progbits\n");
    let warned = gas(
        &t,
        "as",
        &[],
        "w.s",
        "\t.globl foo\nfoo:\tret\n\t.section .gnu.warning.foo\n\t.string \"foo is deprecated\"\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let map = t.path("out.map");
    let map_arg = format!("-Map={}", map.display());
    for option in ["--verbose", "--trace", "-t", "-M", "--stats", map_arg.as_str()] {
        let exe = t.path("out");
        let _ = std::fs::remove_file(&exe);
        let out = ld(&["--fatal-warnings", option], &[&main, &plain], &exe);
        let stderr = assert_success(&out);
        assert!(exe.exists() && !stderr.contains("deleting"), "{option}: {stderr}");
    }
    let exe = t.path("warned");
    let stderr = rejected(&ld(&["--fatal-warnings", "--verbose"], &[&main, &warned], &exe));
    assert!(stderr.contains("foo is deprecated"), "{stderr}");
}

/// PR ld/679: an `R_X86_64_PC32` access to a protected data symbol was
/// refused in a shared library ("recompile with -fPIC").
/// Checks the library links with no dynamic relocation against the
/// variable, and a program storing and loading through it sees its value.
#[test]
fn pr_679_pc32_access_to_protected_data_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "x.s",
        "\t.text\n\t.globl get\n\t.type get,@function\nget:\tmovl var(%rip), %eax\n\tret\n\
         \t.globl set\n\t.type set,@function\nset:\tmovl %edi, var(%rip)\n\tret\n\
         \t.data\n\t.globl var\n\t.protected var\n\t.type var,@object\n\t.size var,4\nvar:\t.long 1\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    assert!(objdump(&["-r"], &object).contains("R_X86_64_PC32     var"));
    let lib = t.path("libx.so");
    assert_success(&ld(&["-shared"], &[&object], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(!relocs.contains(" var"), "{relocs}");
    let main = t.path("main.c");
    std::fs::write(
        &main,
        "int get(void);\nvoid set(int);\nint main(void) { int a = get(); set(40); return a + get(); }\n",
    )
    .unwrap();
    let exe = t.path("main");
    let dir = t.dir.path().to_str().unwrap();
    assert_success(&link_with(driver(&t, "gcc"), &["-L", dir], &[&main, Path::new("-lx")], &exe));
    assert_eq!(run_with_library_path(&exe, dir).status.code(), Some(41));
}

/// The object for the PE `.def` tests: a function `g` to export.
fn b02_pe_object(t: &TestDir) -> Option<PathBuf> {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return None;
    }
    Some(gas(t, "x86_64-w64-mingw32-as", &[], "d.s", "\t.text\n\t.globl g\ng:\tmovl $2, %eax\n\tret\n"))
}

/// PR ld/753: a malformed `BASE` directive in a `.def` file (`BASE
/// 0x1c000000` instead of `BASE=0x1c000000`) crashed ld.
/// Checks each malformed form is refused with an ordinary diagnostic, and
/// the well-formed `LIBRARY ... BASE=` sets the image base.
#[test]
fn pr_753_malformed_def_base_is_a_clean_error() {
    let t = TestDir::new();
    let Some(object) = b02_pe_object(&t) else { return };
    let def = t.path("foo.def");
    for (i, text) in [
        "LIBRARY foo.dll\nBASE 0x1c000000\nEXPORTS\n g\n",
        "BASE 0x1c000000\nEXPORTS\n g\n",
        "LIBRARY foo.dll BASE 0x1c000000\nEXPORTS\n g\n",
        "LIBRARY foo.dll BASE=\nEXPORTS\n g\n",
    ]
    .into_iter()
    .enumerate()
    {
        std::fs::write(&def, text).unwrap();
        let dll = t.path(&format!("bad{i}.dll"));
        rejected(&ld(&["-m", "i386pep", "--shared", "-e", "g"], &[&object, &def], &dll));
    }
    std::fs::write(&def, "LIBRARY foo.dll BASE=0x1c000000\nEXPORTS\n g\n").unwrap();
    let dll = t.path("foo.dll");
    assert_success(&ld(&["-m", "i386pep", "--shared", "-e", "g"], &[&object, &def], &dll));
    assert_eq!(b02_image_base(&dll), 0x1c00_0000);
}

/// PR ld/754: when a DLL was linked with a `.def` file, `--image-base` and
/// `--enable-auto-image-base` were silently ignored even though the file
/// had no `BASE`.
/// Checks both options take effect with a `.def` file that sets no base.
#[test]
fn pr_754_image_base_options_apply_with_def_file() {
    let t = TestDir::new();
    let Some(object) = b02_pe_object(&t) else { return };
    let def = t.path("foo.def");
    std::fs::write(&def, "LIBRARY foo.dll\nEXPORTS\n g\n").unwrap();
    let link = |name: &str, options: &[&str], inputs: &[&Path]| {
        let dll = t.path(name);
        let args = [&["-m", "i386pep", "--shared", "-e", "g"][..], options].concat();
        assert_success(&ld(&args, inputs, &dll));
        b02_image_base(&dll)
    };
    let default = link("default.dll", &[], &[&object, &def]);
    assert_eq!(link("a.dll", &["--image-base=0x10000000"], &[&object, &def]), 0x1000_0000);
    assert_eq!(link("b.dll", &["--image-base=0x10000000"], &[&def, &object]), 0x1000_0000);
    let auto = link("auto.dll", &["--enable-auto-image-base"], &[&object, &def]);
    assert_ne!(auto, default, "--enable-auto-image-base kept the default base {default:#x}");
}

/// PR ld/815: with `--as-needed` (as gcc passes around `-lgcc_s`), a
/// library only shared libraries needed was dropped and their references
/// to it reported as undefined (`libstdc++.so.6: undefined reference to
/// `_Unwind_Resume@GCC_3.0'`).
/// Checks an `--as-needed` library satisfies a shared library's reference:
/// it becomes DT_NEEDED when that library does not list it, the link
/// succeeds when it does, and both programs run.
#[test]
fn pr_815_as_needed_library_satisfies_shared_library_references() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "b.c", "int f(void) { return 5; }\n");
    write(&t, "a.c", "extern int f(void);\nint a(void) { return f() + 1; }\n");
    write(&t, "m.c", "extern int a(void);\nint main(void) { return a(); }\n");
    let dir = t.dir.path().to_str().unwrap();
    let shared = |name: &str, extra: &[&str]| {
        let lib = t.path(name);
        let args = [&["-fPIC", "-shared", "-L", dir][..], extra].concat();
        assert_success(&link_with(driver(&t, "gcc"), &args, &[], &lib));
    };
    shared("libb.so", &["b.c"]);
    shared("liba.so", &["a.c"]);
    shared("liba2.so", &["a.c", "-lb"]);
    for (name, lib) in [("p1", "-la"), ("p2", "-la2")] {
        let exe = t.path(name);
        let args = ["m.c", "-L", dir, lib, "-Wl,--as-needed", "-lb", "-Wl,--no-as-needed"];
        let out = link_with(driver(&t, "gcc"), &args, &[], &exe);
        assert_success(&out);
        if name == "p1" {
            assert!(readelf_stdout(&["-dW"], &exe).contains("[libb.so]"), "{name}");
        }
        assert_eq!(run_with_library_path(&exe, dir).status.code(), Some(6), "{name}");
    }
}

/// PR ld/579: `-Map` with an Etherboot-style script (`-N`, `-Ttext`
/// overriding an output section holding only assignments, a
/// `DEFINED`-guarded assignment, `/DISCARD/`) hit "internal error ldlang.c
/// 1974"; without `-Map` the link worked.
/// Checks the reduced i386 link writes the map and the symbols the script
/// computes.
#[test]
fn pr_579_map_file_with_etherboot_style_script() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "prefix.s",
        "\t.section .text16.nocompress,\"ax\",@progbits\n\t.globl _in_call\n_in_call:\tret\n\
         \t.section .prefix,\"ax\",@progbits\n\t.byte 0xeb\n\t.text\n\t.globl main_loop\n\
         main_loop:\tcall _in_call\n\tret\n\t.section .text.extra,\"ax\",@progbits\n\tret\n\
         \t.section .rodata\n\t.long main_loop\n\t.data\n\t.long 1\n\t.bss\n\t.zero 16\n\t.comm heap, 64, 32\n\
         \t.section .stack,\"aw\",@nobits\n\t.zero 256\n\t.section .comment\n\t.string \"x\"\n",
    );
    let script = t.path("etherboot.lds");
    std::fs::write(
        &script,
        "OUTPUT_FORMAT(\"elf32-i386\", \"elf32-i386\", \"elf32-i386\")\nOUTPUT_ARCH(i386)\nENTRY(_in_call)\n\
         SECTIONS {\n\
         \t.prefix : {\n\t\t_prefix_start = . ;\n\t\t*(.prefix)\n\t\t. = ALIGN(16);\n\t\t_prefix_end = . ;\n\
         \t\tdecompress = DEFINED(decompress) ? decompress : 0 ;\n\t} = 0x9090\n\
         \t_prefix_size = _prefix_end - _prefix_start;\n\
         \t.text : {\n\t\t. = ALIGN(16);\n\t\t_text = . ;\n\t\t_runtime_start = . ;\n\t}\n\
         \t.text.nocompress : {\n\t\t*(.text*.nocompress)\n\t\t_compressed_binary_end = . ;\n\t} = 0x9090\n\
         \t.text.compress : {\n\t\t*(.text)\n\t\t*(.text.*)\n\t} = 0x9090\n\
         \t.rodata : { *(.rodata) *(.rodata.*) }\n\t.data : { *(.data) *(.data.*) }\n\t_edata = . ;\n\
         \t_binary_end = decompress ? _compressed_binary_end : _edata ;\n\t. = ALIGN(16);\n\
         \t.bss : { *(.bss) *(.bss.*) }\n\t_ebss = .;\n\t.stack : { *(.stack) }\n\t_end = . ;\n\
         \t_runtime_size = _end - _runtime_start ;\n\t/DISCARD/ : { *(.comment) *(.note) }\n}\n",
    )
    .unwrap();
    let map = t.path("etherboot.map");
    let exe = t.path("3c509.rom.rt");
    let args = ["-m", "elf_i386", "-Map", map.to_str().unwrap(), "-N", "-T", script.to_str().unwrap()];
    assert_success(&ld(&[&args[..], &["-Ttext", "0x20000"]].concat(), &[&object], &exe));
    let map = std::fs::read_to_string(&map).unwrap();
    assert!(map.contains(".text.compress") && map.contains("decompress"), "{map}");
    let symbols = readelf_stdout(&["-sW"], &exe);
    let (data, _, data_size) = b02_section(&readelf_stdout(&["-SW"], &exe), ".data");
    assert_eq!(b02_symbol(&symbols, "_text"), 0x20000, "{symbols}");
    assert_eq!(b02_symbol(&symbols, "decompress"), 0, "{symbols}");
    assert_eq!(b02_symbol(&symbols, "_binary_end"), data + data_size, "{symbols}");
}
