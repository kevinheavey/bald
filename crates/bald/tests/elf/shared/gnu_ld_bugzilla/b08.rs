//! Batch b08: GNU ld bugzilla PRs 6938-10317 (linkonce pairs, IFUNC in executables, ARM/SPARC/PPC64 relocs, PE TLS).

use super::*;

/// The lines of `readelf <args> <file>` output that contain `needle`.
fn b08_lines(args: &[&str], file: &Path, needle: &str) -> Vec<String> {
    readelf_stdout(args, file).lines().filter(|line| line.contains(needle)).map(str::to_owned).collect()
}

/// The value `nm` reports for `name` in `file`.
fn b08_symbol(file: &Path, name: &str) -> u64 {
    nm(&[], file)
        .lines()
        .find_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() == 3 && fields[2] == name).then(|| u64::from_str_radix(fields[0], 16).unwrap())
        })
        .unwrap_or_else(|| panic!("no symbol {name} in {}", file.display()))
}

/// Link `args` with a gcc-like `compiler` through Bald and check it worked.
fn b08_driver_ok(t: &TestDir, compiler: &str, args: &[&str]) {
    let out = driver(t, compiler).args(args).output().unwrap();
    assert!(out.status.success(), "{compiler} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// PR ld/7027: a 64-bit SPARC `R_SPARC_WPLT30` call against a local
/// section symbol made GNU ld fail a shared link with "could not read
/// symbols: Bad value".
/// Checks the shared library links and the call reaches the local function.
#[test]
fn pr_7027_sparc64_wplt30_against_local_section_symbol() {
    if !have(&["sparc64-linux-gnu-as", "sparc64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "sparc64-linux-gnu-as",
        &["-64", "-K", "PIC"],
        "wplt.s",
        "\t.section .text.helper,\"ax\",@progbits\n\t.align 4\nhelper:\n\tretl\n\t mov 7, %o0\n\
         \t.text\n\t.align 4\n\t.globl entry\n\t.type entry,#function\nentry:\n\tsave %sp, -192, %sp\n\
         \t.reloc ., R_SPARC_WPLT30, .text.helper\n\t.word 0x40000000\n\t nop\n\tret\n\t restore %o0, 0, %o0\n\
         \t.size entry,.-entry\n",
    );
    assert!(readelf_stdout(&["-rW"], &object).contains("R_SPARC_WPLT30"));
    let lib = t.path("libwplt.so");
    let out = ld(&["-m", "elf64_sparc", "-shared"], &[&object], &lib);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let objdump = checked(Command::new("sparc64-linux-gnu-objdump").arg("-d").arg(&lib));
    let disassembly = String::from_utf8_lossy(&objdump.stdout);
    let call = disassembly.lines().find(|line| line.contains("\tcall ")).unwrap_or_else(|| panic!("{disassembly}"));
    assert!(call.contains("<helper>"), "{call}");
}

/// PR ld/7041: `ld -pie` on PowerPC64 linked a program calling an
/// undefined `.foo` without reporting it.
/// Checks ELFv1 (`bl .foo`) and ELFv2 (`bl foo`) PIE links fail naming the
/// undefined symbol.
#[test]
fn pr_7041_ppc64_pie_reports_undefined_symbols() {
    if !have(&["powerpc64-linux-gnu-as", "powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    for (tool, emulation, source, name) in [
        ("powerpc64-linux-gnu-as", "elf64ppc", "\t.text\n\t.globl _start\n_start:\n\tbl .foo\n\tnop\n", ".foo"),
        (
            "powerpc64le-linux-gnu-as",
            "elf64lppc",
            "\t.abiversion 2\n\t.text\n\t.globl _start\n_start:\n\tbl foo\n\tnop\n",
            "foo",
        ),
    ] {
        let object = gas(&t, tool, &["-a64"], &format!("{emulation}.s"), source);
        let out = ld(&["-m", emulation, "-pie"], &[&object], &t.path(emulation));
        let stderr = rejected(&out);
        assert!(stderr.contains(&format!("undefined reference to `{name}'")), "{emulation}: {stderr}");
    }
}

/// PR ld/7047: version nodes naming symbols outright lost them to an
/// earlier node's wildcard (`snd_*`) or global `*`, so every symbol got the
/// first version.
/// Checks explicitly named symbols take their own node's version.
#[test]
fn pr_7047_version_script_names_beat_earlier_wildcards() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &[],
        "v.s",
        "\t.text\n\t.globl alsa_lisp, snd_a, snd_b\n\t.type alsa_lisp,@function\nalsa_lisp: ret\n\
         \t.type snd_a,@function\nsnd_a: ret\n\t.type snd_b,@function\nsnd_b: ret\n",
    );
    let scripts = [
        "ALSA_0.9 {\n  global:\n    *;\n};\nALSA_0.9.3 {\n  global:\n    snd_b;\n} ALSA_0.9;\n\
         ALSA_0.9.5 {\n  global:\n    alsa_lisp;\n} ALSA_0.9.3;\n",
        "ALSA_0.9 {\n  global:\n    snd_*;\n    alsa_*;\n  local:\n    *;\n};\nALSA_0.9.3 {\n  global:\n    snd_b;\n\
         } ALSA_0.9;\nALSA_0.9.5 {\n  global:\n    alsa_lisp;\n} ALSA_0.9.3;\n",
    ];
    for (index, script) in scripts.iter().enumerate() {
        let map = format!("v{index}.map");
        write(&t, &map, script);
        let lib = t.path(&format!("libv{index}.so"));
        let version_script = format!("--version-script={}", t.path(&map).display());
        let out = ld(&["-m", "elf_x86_64", "-shared", &version_script], &[&object], &lib);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
        for versioned in ["snd_a@@ALSA_0.9", "snd_b@@ALSA_0.9.3", "alsa_lisp@@ALSA_0.9.5"] {
            assert!(
                dynsym.lines().any(|line| line.split_whitespace().last() == Some(versioned)),
                "{script}\n{versioned}:\n{dynsym}"
            );
        }
    }
}

/// PR ld/7093: `ld -r -b binary` for ARM aborted with an internal error in
/// bfd_elf_get_elf_syms, as the ARM backend treated the binary input as an
/// ARM ELF object.
/// Checks the relocatable is an ARM object defining the `_binary_*`
/// symbols, and that a program linked with it prints the blob under qemu.
#[test]
fn pr_7093_arm_relocatable_from_binary_input() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "blob", "hello blob\n");
    let blob = t.path("blob.o");
    let out = gnu()
        .args(["-m", "armelf_linux_eabi", "-r", "-b", "binary", "blob", "-o"])
        .arg(&blob)
        .current_dir(t.dir.path())
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(readelf_stdout(&["-h"], &blob).contains("ARM"));
    let symbols = readelf_stdout(&["-sW"], &blob);
    for name in ["_binary_blob_start", "_binary_blob_end", "_binary_blob_size"] {
        assert!(symbols.contains(name), "{name}:\n{symbols}");
    }
    write(
        &t,
        "main.c",
        "#include <stdio.h>\nextern const char _binary_blob_start[], _binary_blob_end[];\n\
         int main(void) {\n  int n = (int)(_binary_blob_end - _binary_blob_start);\n\
         printf(\"%d %.*s\", n, n, _binary_blob_start);\n  return 0;\n}\n",
    );
    b08_driver_ok(&t, "arm-linux-gnueabihf-gcc", &["main.c", "blob.o", "-o", "blob-main"]);
    let run = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &t.path("blob-main"));
    assert_eq!(String::from_utf8_lossy(&run.stdout), "11 hello blob\n");
}

/// PR ld/9679: a weak hidden definition overridden by a global one did not
/// pass its visibility on, so a `-fPIC` shared link failed with
/// "relocation R_X86_64_PC32 against symbol `foo' can not be used when
/// making a shared object".
/// Checks the shared link succeeds in either input order, `foo` stays out
/// of `.dynsym` and is local in `.symtab`, and no dynamic relocation is left.
#[test]
fn pr_9679_weak_hidden_definition_hides_the_overriding_one() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let strong =
        cc(&t, "gcc", &[], "strong.s", "\t.text\n\t.globl foo\n\t.type foo,@function\nfoo:\n\tmovl $1, %eax\n\tret\n");
    let weak = cc(
        &t,
        "gcc",
        &[],
        "weak.s",
        "\t.text\n\t.weak foo\n\t.hidden foo\n\t.type foo,@function\nfoo:\n\tmovl $2, %eax\n\tret\n\
         \t.globl bar\n\t.type bar,@function\nbar:\n\tleaq foo(%rip), %rax\n\tret\n",
    );
    assert!(readelf_stdout(&["-rW"], &weak).contains("R_X86_64_PC32"));
    for (name, inputs) in [("ab", [&strong, &weak]), ("ba", [&weak, &strong])] {
        let lib = t.path(&format!("lib{name}.so"));
        let out = ld(&["-m", "elf_x86_64", "-shared"], &[inputs[0].as_path(), inputs[1].as_path()], &lib);
        assert!(out.status.success(), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
        assert!(!dynsym.lines().any(|line| line.split_whitespace().last() == Some("foo")), "{name}:\n{dynsym}");
        let symtab = b08_lines(&["-sW"], &lib, " foo");
        assert!(symtab.iter().all(|line| line.contains("LOCAL")), "{name}: {symtab:?}");
        assert!(readelf_stdout(&["-rW"], &lib).contains("no relocations"), "{name}");
    }
}

/// PR ld/9827: `-q` (`--emit-relocs`) on a dynamic executable hit a BFD
/// assertion on the size of the output relocation section headers.
/// Checks a gcc-driven dynamic link with `-q` after the object runs and
/// keeps `.rela.text`.
#[test]
fn pr_9827_emit_relocs_in_dynamic_executable() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "t.c", "int main(void) { return 0; }\n");
    b08_driver_ok(&t, "gcc", &["-no-pie", "t.c", "-Wl,-q", "-Wl,--eh-frame-hdr", "-o", "t"]);
    assert_eq!(run(&t.path("t")).status.code(), Some(0));
    let rela = b08_lines(&["-SW"], &t.path("t"), ".rela.text");
    assert_eq!(rela.len(), 1, "{rela:?}");
}

/// PR ld/9862: the ARM EABI attribute merging tests failed: the merged
/// `Tag_also_compatible_with` and architecture were wrong.
/// Checks `ld -r` of a v4T object compatible with v6-M and a v6-M object
/// compatible with v4T keeps v4T plus `Tag_also_compatible_with: v6-M`, and
/// that merging v6T2 with v6K gives v7 with Thumb-2 in either order.
#[test]
fn pr_9862_arm_eabi_attribute_merging() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let v4t = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "attr4a.s",
        "\t.cpu arm7tdmi\n\t.eabi_attribute Tag_CPU_arch, 2\n\
         \t.eabi_attribute Tag_also_compatible_with, \"\\006\\013\"\n\
         \t.eabi_attribute Tag_ABI_FP_number_model, 3\n\t.eabi_attribute Tag_ABI_VFP_args, 3\n",
    );
    let v6m = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "attr4b.s",
        "\t.cpu cortex-m1\n\t.eabi_attribute Tag_CPU_arch, 11\n\
         \t.eabi_attribute Tag_also_compatible_with, \"\\006\\002\"\n\
         \t.eabi_attribute Tag_ABI_FP_number_model, 0\n\t.eabi_attribute Tag_ABI_VFP_args, 0\n",
    );
    let merged = t.path("attr4.o");
    let out = ld(&["-m", "armelf_linux_eabi", "-r"], &[&v4t, &v6m], &merged);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let attributes = readelf_stdout(&["-A"], &merged);
    for line in [
        "Tag_CPU_arch: v4T",
        "Tag_CPU_arch_profile: Microcontroller",
        "Tag_THUMB_ISA_use: Thumb-1",
        "Tag_ABI_FP_number_model: IEEE 754",
        "Tag_also_compatible_with: v6-M",
    ] {
        assert!(attributes.lines().any(|row| row.trim() == line), "{line}:\n{attributes}");
    }
    let v6t2_source = "\t.cpu arm1156t2f-s\n\t.eabi_attribute 4, \"arch_v6t2\"\n";
    let v6t2 = gas(&t, "arm-linux-gnueabihf-as", &[], "v6t2.s", v6t2_source);
    let v6k = gas(&t, "arm-linux-gnueabihf-as", &[], "v6k.s", "\t.cpu mpcore\n\t.eabi_attribute 4, \"arch_v6k\"\n");
    for (name, inputs) in [("fwd", [&v6t2, &v6k]), ("rev", [&v6k, &v6t2])] {
        let merged = t.path(&format!("arch-{name}.o"));
        let out = ld(&["-m", "armelf_linux_eabi", "-r"], &[inputs[0].as_path(), inputs[1].as_path()], &merged);
        assert!(out.status.success(), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        let attributes = readelf_stdout(&["-A"], &merged);
        for line in ["Tag_CPU_arch: v7", "Tag_ARM_ISA_use: Yes", "Tag_THUMB_ISA_use: Thumb-2"] {
            assert!(attributes.lines().any(|row| row.trim() == line), "{name} {line}:\n{attributes}");
        }
    }
}

/// PR ld/9863: on ARM GNU/Linux the default script defined `__data_start`
/// outright, so a shared library exported it and the next link against
/// that library warned "type and size of dynamic symbol `__data_start' are
/// not defined" (ld-elf "Weak symbols in dynamic objects 1").
/// Checks the support library does not export `__data_start`, the main
/// link is quiet, and its word refers to the library's weak `foo`.
#[test]
fn pr_9863_arm_weak_dynamic_symbols_without_data_start_warning() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let support = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "weak-dyn-1a.s",
        "\t.globl foo\n\t.weak foo\n\t.type foo,%object\n\t.size foo,1\n\t.globl bar\n\t.type bar,%object\n\
         \t.size bar,1\n\t.data\nfoo:\nbar:\n\t.byte 1\n",
    );
    let main = gas(&t, "arm-linux-gnueabihf-as", &[], "weak-dyn-1b.s", "\t.data\n\t.dc.a foo\n");
    write(
        &t,
        "weak-dyn-1.ld",
        "SECTIONS\n{\n  . = SIZEOF_HEADERS;\n  . = 0x800000;\n  PROVIDE (bar = .);\n\
         .data : {\n    *(.data)\n  }\n}\n",
    );
    let support_lib = t.path("libweakdyn1a.so");
    let out = ld(&["-m", "armelf_linux_eabi", "-shared"], &[&support], &support_lib);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &support_lib);
    assert!(!dynsym.contains("__data_start"), "{dynsym}");
    let script = format!("-T{}", t.path("weak-dyn-1.ld").display());
    let main_lib = t.path("libweakdyn1b.so");
    let out = ld(&["-m", "armelf_linux_eabi", "-shared", &script], &[&support_lib, &main], &main_lib);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    assert!(!stderr.contains("warning"), "{stderr}");
    let relocs = b08_lines(&["-rW"], &main_lib, "R_ARM_ABS32");
    assert!(relocs.len() == 1 && relocs[0].trim_end().ends_with("foo"), "{relocs:?}");
}

/// PR ld/9923: a PE link where `__tls_used` was declared global but never
/// defined crashed GNU ld while it filled in the TLS data directory.
/// Checks for x86-64 PE (`_tls_used`): an unreferenced undefined symbol
/// does not crash and leaves the TLS directory empty if the link succeeds,
/// a referenced one is a clean error, and a definition fills directory 9.
#[test]
fn pr_9923_pe_undefined_tls_used_does_not_crash() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let tls_directory = |image: &Path| -> String {
        let headers = objdump(&["-p"], image);
        headers.lines().find(|line| line.starts_with("Entry 9 ")).unwrap_or_else(|| panic!("{headers}")).to_owned()
    };
    let declared = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "declared.s",
        "\t.globl _tls_used\n\t.text\n\t.globl mainCRTStartup\nmainCRTStartup:\n\tret\n",
    );
    let exe = t.path("declared.exe");
    let out = ld(&["-m", "i386pep"], &[&declared], &exe);
    no_crash(&out);
    if out.status.success() {
        let entry = tls_directory(&exe);
        assert!(entry.starts_with("Entry 9 0000000000000000 00000000"), "{entry}");
    }
    let referenced = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "referenced.s",
        "\t.text\n\t.globl mainCRTStartup\nmainCRTStartup:\n\tleaq _tls_used(%rip), %rax\n\tret\n",
    );
    let stderr = rejected(&ld(&["-m", "i386pep"], &[&referenced], &t.path("referenced.exe")));
    assert!(stderr.contains("_tls_used"), "{stderr}");
    let defined = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "defined.s",
        "\t.section .rdata$T,\"dr\"\n\t.globl _tls_used\n\t.p2align 3\n_tls_used:\n\t.zero 40\n\t.text\n\
         \t.globl mainCRTStartup\nmainCRTStartup:\n\tret\n",
    );
    let exe = t.path("defined.exe");
    let out = ld(&["-m", "i386pep"], &[&defined], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let rva = b08_symbol(&exe, "_tls_used") - 0x1_4000_0000;
    let entry = tls_directory(&exe);
    assert!(entry.starts_with(&format!("Entry 9 {rva:016x} 00000028")), "{entry}");
}

/// PR ld/9934: glibc's `crtn.o`, after `strip --strip-unneeded`, holds only
/// `R_ARM_V4BX` relocations against no symbol; GNU ld died with SIGFPE
/// linking shared libraries with it.
/// Checks such a stripped object links into a shared library, and with
/// `--fix-v4bx` its `bx lr` becomes `mov pc, lr`.
#[test]
fn pr_9934_arm_stripped_object_with_symbolless_relocations() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-strip"]) {
        return;
    }
    let t = TestDir::new();
    let crtn =
        gas(&t, "arm-linux-gnueabihf-as", &["-march=armv4t"], "crtn.s", "\t.section .init,\"ax\",%progbits\n\tbx lr\n");
    let stripped = t.path("crtn-stripped.o");
    checked(Command::new("arm-linux-gnueabihf-strip").arg("--strip-unneeded").arg(&crtn).arg("-o").arg(&stripped));
    assert!(readelf_stdout(&["-rW"], &stripped).contains("R_ARM_V4BX"));
    let function =
        gas(&t, "arm-linux-gnueabihf-as", &[], "f.s", "\t.text\n\t.globl f\n\t.type f,%function\nf:\n\tbx lr\n");
    let plain = t.path("plain.so");
    let out = ld(&["-m", "armelf_linux_eabi", "-shared"], &[&function, &stripped], &plain);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let fixed = t.path("fixed.so");
    let out = ld(&["-m", "armelf_linux_eabi", "-shared", "--fix-v4bx"], &[&function, &stripped], &fixed);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let init = objdump(&["-s", "-j", ".init"], &fixed);
    assert!(init.contains("0ef0a0e1"), "{init}");
}

/// PR ld/10073: GNU ld did not implement `R_ARM_THM_PC8` (Thumb `LDR`
/// literal / `ADR`, word-scaled from `Align(P, 4)`), so IAR objects did not
/// link.
/// Checks two loads, one at a word-aligned and one at a halfword-aligned
/// place, fetch their literals: the program exits with 30 + 12 under qemu.
#[test]
fn pr_10073_arm_thm_pc8_relocation() {
    if !have(&["arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &["-mcpu=cortex-m0"],
        "pc8.s",
        "\t.syntax unified\n\t.thumb\n\t.section .text.a,\"ax\",%progbits\n\t.p2align 2\n\t.globl _start\n\
         \t.type _start,%function\n\t.thumb_func\n_start:\n\t.reloc ., R_ARM_THM_PC8, lit\n\t.inst.n 0x48ff\n\
         \t.reloc ., R_ARM_THM_PC8, lit2\n\t.inst.n 0x49ff\n\tadds r0, r0, r1\n\tmovs r7, #1\n\tsvc #0\n\
         \t.section .text.b,\"ax\",%progbits\n\t.p2align 2\nlit:\n\t.word 30\nlit2:\n\t.word 12\n",
    );
    assert_eq!(b08_lines(&["-rW"], &object, "R_ARM_THM_PC8").len(), 2);
    let exe = t.path("pc8");
    let out = ld(&["-m", "armelf_linux_eabi"], &[&object], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe).status.code(), Some(42));
}

/// PR ld/10205: an `STT_GNU_IFUNC` function defined in the executable
/// itself crashed dynamic programs and was never resolved in static ones.
/// Checks the resolver's choice runs in non-PIE, PIE and static programs.
#[test]
fn pr_10205_ifunc_defined_in_executable() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "foo.c",
        "#include <stdio.h>\nint global = 1;\n\
         static int minus_one(int x) { printf(\"minus_one %d\\n\", x); return -1; }\n\
         static int zero(int x) { printf(\"zero %d\\n\", x); return 0; }\n\
         void *foo_ifunc(void) __asm__(\"foo\");\nvoid *foo_ifunc(void) { return global ? minus_one : zero; }\n\
         __asm__(\".type foo, %gnu_indirect_function\");\n",
    );
    write(&t, "prog.c", "extern int foo(int);\nint main(void) { return foo(-3) + 1; }\n");
    for mode in ["-no-pie", "-pie", "-static"] {
        let exe = format!("prog{mode}");
        b08_driver_ok(&t, "gcc", &[mode, "prog.c", "foo.c", "-o", &exe]);
        let out = run(&t.path(&exe));
        assert_eq!(out.status.code(), Some(0), "{mode}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "minus_one -3\n", "{mode}");
    }
}

/// PR ld/10269: a local (`.local`) `STT_GNU_IFUNC` symbol in an executable
/// was not given an IRELATIVE slot, so calls and pointers went to the
/// resolver itself.
/// Checks a call and a stored pointer both reach the selected function in
/// non-PIE, PIE, static and static-PIE programs.
#[test]
fn pr_10269_local_ifunc_in_executable() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "local.c",
        "extern void abort(void);\nstatic int foo1(void) { return 1; }\nstatic int foo2(void) { return 2; }\n\
         extern __typeof(foo1) foo1 __attribute__((used));\nextern __typeof(foo2) foo2 __attribute__((used));\n\
         asm(\".local foo\\n\\t.type foo, @gnu_indirect_function\\nfoo:\\n\\tleaq foo1(%rip), %rax\\n\\tretq\\n\
         \\t.size foo, .-foo\\n\");\nextern int foo(void);\nint (*volatile p)(void) = foo;\n\
         int main(void) {\n  if (foo() != 1 || p() != 1)\n    abort();\n  return 0;\n}\n",
    );
    for (mode, flag) in [("no-pie", "-no-pie"), ("pie", "-pie"), ("static", "-static"), ("static-pie", "-static-pie")] {
        let exe = format!("local-{mode}");
        b08_driver_ok(&t, "gcc", &["-O0", "-fPIE", flag, "local.c", "-o", &exe]);
        assert_eq!(run(&t.path(&exe)).status.code(), Some(0), "{mode}");
    }
}

/// PR ld/10270: an executable whose IFUNC definition overrode a shared
/// library's function and whose address was taken exported the symbol as
/// IFUNC, so the library and the executable saw different addresses.
/// Checks a non-PIE program's `foo` is a plain `FUNC` in `.dynsym`, both
/// sides call the executable's choice, and both see the same address.
#[test]
fn pr_10270_executable_ifunc_address_matches_shared_library() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "lib.c",
        "int foo(void) { return 10; }\nvoid *lib_foo_addr(void) { return (void *)foo; }\n\
         int lib_call_foo(void) { return foo(); }\n",
    );
    write(
        &t,
        "main.c",
        "#include <stdio.h>\nstatic int impl(void) { return 42; }\nstatic void *resolve(void) { return impl; }\n\
         int foo(void) __attribute__((ifunc(\"resolve\")));\nvoid *lib_foo_addr(void);\nint lib_call_foo(void);\n\
         int main(void) {\n  void *mine = (void *)foo;\n\
         printf(\"%d %d %d\\n\", foo(), lib_call_foo(), mine == lib_foo_addr());\n  return 0;\n}\n",
    );
    b08_driver_ok(&t, "gcc", &["-shared", "-fPIC", "lib.c", "-o", "libf.so"]);
    b08_driver_ok(&t, "gcc", &["-no-pie", "main.c", "-L.", "-lf", "-o", "main"]);
    let exe = t.path("main");
    let foo = b08_lines(&["--dyn-syms", "-W"], &exe, " foo");
    assert!(foo.len() == 1 && foo[0].contains(" FUNC ") && !foo[0].contains("UND"), "{foo:?}");
    let out = run_with_library_path(&exe, t.dir.path());
    assert_eq!(String::from_utf8_lossy(&out.stdout), "42 42 1\n", "{}", String::from_utf8_lossy(&out.stderr));
}

/// PR ld/10317: a section placed so that it ends at a fixed address
/// (`.foo 16K - SIZEOF(.foo)`) was asked for as a feature; the address
/// depends on the section's own size.
/// Checks `.foo` ends exactly at 16K and `_foo_begin` is its start.
#[test]
fn pr_10317_section_address_from_its_own_size() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &[],
        "foo.s",
        "\t.text\n\t.globl _start\n_start:\n\tret\n\t.quad _foo_begin, _foo_end\n\
         \t.section .foo,\"aw\",@progbits\n\t.fill 0x123,1,1\n",
    );
    write(
        &t,
        "foo.ld",
        "SECTIONS {\n  .text 0x1000 : { *(.text) }\n  .foo 16K - SIZEOF(.foo) :\n  {\n\
         PROVIDE (_foo_begin = .);\n    *(.foo)\n  }\n  PROVIDE (_foo_end = .);\n}\n",
    );
    let exe = t.path("foo");
    let script = format!("-T{}", t.path("foo.ld").display());
    let out = ld(&["-m", "elf_x86_64", &script], &[&object], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(b08_symbol(&exe, "_foo_end"), 0x4000);
    assert_eq!(b08_symbol(&exe, "_foo_begin"), 0x4000 - 0x123);
    let section = b08_lines(&["-SW"], &exe, " .foo ");
    assert!(section.len() == 1 && section[0].contains("0000000000003edd"), "{section:?}");
}

/// PR ld/6996: a `.gnu.linkonce.r.foo` table whose code twin
/// `.gnu.linkonce.t.foo` lost to an earlier copy kept its relocations
/// against the discarded code, and the link failed with "defined in
/// discarded section" errors.
/// Checks the orphaned `.gnu.linkonce.r.foo` goes with its `.t` twin: the
/// program links and calls the first `foo`.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 6996): .gnu.linkonce.r.X kept after its .gnu.linkonce.t.X twin is discarded -> 'relocation refers to discarded section' (GNU drops both)"]
fn pr_6996_linkonce_r_is_discarded_with_its_linkonce_t() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let first = cc(
        &t,
        "gcc",
        &[],
        "first.s",
        "\t.section .gnu.linkonce.t.foo,\"ax\",@progbits\n\t.globl foo\n\t.type foo,@function\nfoo:\n\
         \tmovl $7, %eax\n\tret\n\t.text\n\t.globl _start\n_start:\n\tcall foo\n\tmovl %eax, %edi\n\
         \tmovl $60, %eax\n\tsyscall\n",
    );
    let second = cc(
        &t,
        "gcc",
        &[],
        "second.s",
        "\t.section .gnu.linkonce.t.foo,\"ax\",@progbits\n\t.globl foo\n\t.type foo,@function\nfoo:\n\
         \tmovl $8, %eax\n.L1:\n\tret\n\t.section .gnu.linkonce.r.foo,\"a\",@progbits\n\t.long .L1\n",
    );
    let exe = t.path("linkonce");
    let out = ld(&["-m", "elf_x86_64"], &[&first, &second], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(run(&exe).status.code(), Some(7));
}
