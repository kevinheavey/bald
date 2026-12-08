//! Batch b07: GNU ld PRs 5670-6931.

use super::*;

/// `gcc <args> <inputs> -o <out>` (or another compiler driver) linking
/// through Bald.
fn b07_driver(t: &TestDir, compiler: &str, args: &[&str], inputs: &[&Path], out: &Path) -> Output {
    link_with(driver(t, compiler), args, inputs, out)
}

/// The value of symbol `name` as `nm` prints it.
#[track_caller]
fn b07_sym(file: &Path, name: &str) -> u64 {
    let symbols = nm(&[], file);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(name))
        .unwrap_or_else(|| panic!("no {name} in\n{symbols}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// The (VMA, LMA) of output section `name`, from `objdump -h`.
#[track_caller]
fn b07_vma_lma(file: &Path, name: &str) -> (u64, u64) {
    let headers = objdump(&["-h"], file);
    let line = headers
        .lines()
        .find(|line| line.split_whitespace().nth(1) == Some(name))
        .unwrap_or_else(|| panic!("no {name} in\n{headers}"));
    let fields: Vec<_> = line.split_whitespace().collect();
    let hex = |field: &str| u64::from_str_radix(field, 16).unwrap();
    (hex(fields[3]), hex(fields[4]))
}

/// PR ld/5692: `ld --warn-unresolved-symbols -b binary /dev/null` crashed
/// reading the (absent) symbols of an empty binary input.
/// Checks that an empty `-b binary` input links cleanly on x86-64 and ARM
/// and gets a zero-sized `_binary_*` symbol set.
#[test]
fn pr_5692_empty_binary_input_with_warn_unresolved() {
    let t = TestDir::new();
    std::fs::write(t.path("empty.bin"), b"").unwrap();
    for emulation in ["elf_x86_64", "armelf_linux_eabi"] {
        let out = t.path(&format!("empty-{emulation}"));
        let mut command = gnu();
        command.current_dir(t.dir.path());
        let args = ["-m", emulation, "--warn-unresolved-symbols", "-b", "binary", "empty.bin"];
        let result = link_with(command, &args, &[], &out);
        let stderr = no_crash(&result);
        assert!(result.status.success(), "{emulation}: {stderr}");
        assert_eq!(b07_sym(&out, "_binary_empty_bin_size"), 0, "{emulation}");
        assert_eq!(b07_sym(&out, "_binary_empty_bin_start"), b07_sym(&out, "_binary_empty_bin_end"), "{emulation}");
    }
}

/// PR ld/5785: `AT> region` was ignored unless the section also had a
/// different `> region`, so `.bss > RAM AT> RAM` inherited `.data`'s
/// VMA-LMA offset and "overlapped" a ROM section.
/// Checks that the link succeeds and `.bss` gets LMA == VMA in RAM.
#[test]
fn pr_5785_at_region_same_as_vma_region_is_honoured() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "empty.s", "");
    write(
        &t,
        "test.lnk",
        "MEMORY\n{\n  ROM : ORIGIN = 0, LENGTH = 0x1000\n  RAM : ORIGIN = 0x4000, LENGTH = 0x1000\n}\n\
         SECTIONS\n{\n\
           .data : AT(__data_image) { . += 0x110; } > RAM\n\
           .bss : { . += 0x120; } > RAM AT> RAM\n\
           .data_image (NOLOAD) : { __data_image = .; . += SIZEOF(.data); } > ROM\n\
           .xxx : { . += 0x10; } > ROM\n\
           .text : { *(.text) } > ROM\n\
         }\n",
    );
    let out = t.path("test");
    let result = ld(&["-m", "elf_x86_64", "-T"], &[&t.path("test.lnk"), &object], &out);
    let stderr = no_crash(&result);
    assert!(result.status.success(), "{stderr}");
    assert!(!stderr.contains("overlaps"), "{stderr}");
    assert_eq!(b07_vma_lma(&out, ".data"), (0x4000, 0));
    assert_eq!(b07_vma_lma(&out, ".bss"), (0x4110, 0x4110));
    assert_eq!(b07_vma_lma(&out, ".xxx"), (0x110, 0x110));
}

/// PR ld/6022: with a `{ local: *; }` node listed first in the version
/// script, an `-rdynamic` executable exported only the first version's
/// symbols (`sym_ver2@VER_2` went missing).
/// Checks that both versioned symbols are in `.dynsym` and `main` is not.
#[test]
fn pr_6022_local_wildcard_node_keeps_rdynamic_exports() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = t.path("test.c");
    std::fs::write(&source, "void sym_ver1 (void) {}\nvoid sym_ver2 (void) {}\nint main (void) { return 0; }\n")
        .unwrap();
    write(
        &t,
        "local.ver",
        "PRIVATE { local: *; };\nVER_1 { global: sym_ver1; };\nVER_2 { global: sym_ver2; } VER_1;\n",
    );
    let exe = t.path("exe");
    let version_script = format!("-Wl,--version-script={}", t.path("local.ver").display());
    assert_success(&b07_driver(&t, "gcc", &["-rdynamic", &version_script], &[&source], &exe));
    assert!(run(&exe).status.success());
    let dynamic = objdump(&["-T"], &exe);
    let exported = |name: &str, version: &str| {
        dynamic.lines().any(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            fields.last() == Some(&name) && fields.contains(&version)
        })
    };
    assert!(exported("sym_ver1", "VER_1"), "{dynamic}");
    assert!(exported("sym_ver2", "VER_2"), "{dynamic}");
    assert!(!dynamic.lines().any(|line| line.split_whitespace().last() == Some("main")), "{dynamic}");
}

/// PR ld/6443: `-pie` with every TLS model failed to link or produced a
/// needless DT_TEXTREL on x86 and PowerPC; offsets inside the executable's
/// own TLS block are link-time constants.
/// Checks ppc32, ppc64 (ELFv1) and ppc64le PIEs: no TEXTREL, no dynamic
/// TPREL relocation, and the program returns the sum of all five variables.
#[test]
fn pr_6443_pie_with_all_tls_models_on_powerpc() {
    let source = "__thread int a = 1;\n\
                  __thread int b __attribute ((tls_model (\"local-exec\"))) = 2;\n\
                  __thread int c __attribute ((tls_model (\"initial-exec\"))) = 3;\n\
                  __thread int d __attribute ((tls_model (\"local-dynamic\"))) = 4;\n\
                  __thread int e __attribute ((tls_model (\"global-dynamic\"))) = 5;\n\
                  int main (void) { return a + b + c + d + e; }\n";
    for (triple, qemu) in [
        ("powerpc-linux-gnu", "qemu-ppc-static"),
        ("powerpc64-linux-gnu", "qemu-ppc64-static"),
        ("powerpc64le-linux-gnu", "qemu-ppc64le-static"),
    ] {
        let compiler = format!("{triple}-gcc");
        if !have(&[&compiler, qemu]) {
            continue;
        }
        let t = TestDir::new();
        let src = t.path("tls.c");
        std::fs::write(&src, source).unwrap();
        let exe = t.path("tls");
        assert_success(&b07_driver(&t, &compiler, &["-O2", "-fpie", "-pie"], &[&src], &exe));
        let dynamic = readelf_stdout(&["-d"], &exe);
        assert!(!dynamic.contains("TEXTREL"), "{triple}: {dynamic}");
        let relocs = readelf_stdout(&["-rW"], &exe);
        assert!(!relocs.contains("TPREL"), "{triple}: {relocs}");
        let result = qemu_run(qemu, &format!("/usr/{triple}"), &exe);
        assert_eq!(result.status.code(), Some(15), "{triple}: {}", String::from_utf8_lossy(&result.stderr));
    }
}

/// PR ld/6502: `--image-base` and `--enable-auto-image-base` were held in a
/// 32-bit `long`, so x86-64 PE images could not be based above 4 GiB.
/// Checks a 64-bit `--image-base` reaches the header, symbol addresses and
/// an absolute `.quad` pointer, for an EXE and a DLL.
#[test]
fn pr_6502_pe_image_base_above_4gib() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "base.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup:\n ret\n.data\nptr:\n .quad mainCRTStartup\n",
    );
    for (base, extra) in [("0x123450000", &[][..]), ("0x7ff812340000", &["--shared", "-e", "mainCRTStartup"][..])] {
        let out = t.path(&format!("image-{base}"));
        let image_base = format!("--image-base={base}");
        let args = [&["-m", "i386pep", image_base.as_str()][..], extra].concat();
        let result = ld(&args, &[&object], &out);
        assert_success(&result);
        let expected = u64::from_str_radix(base.trim_start_matches("0x"), 16).unwrap();
        let headers = objdump(&["-p"], &out);
        let line = headers.lines().find(|line| line.starts_with("ImageBase")).unwrap();
        let header_base = u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap();
        assert_eq!(header_base, expected, "{headers}");
        let entry = b07_sym(&out, "mainCRTStartup");
        assert!(entry > expected && entry - expected < 0x10000, "{base}: {entry:#x}");
        let data = objdump(&["-s", "-j", ".data"], &out);
        let row = data.lines().find(|line| line.starts_with(' ')).unwrap();
        let hex: String = row.split_whitespace().skip(1).take(2).collect();
        let bytes: Vec<u8> = (0..8).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
        assert_eq!(u64::from_le_bytes(bytes.try_into().unwrap()), entry, "{base}: {data}");
    }
}

/// PR ld/6590: with `--emit-relocs`, ppc64 relocations for linker-generated
/// code (`R_PPC64_TOC16_DS` in PLT call stubs) were placed on the
/// instruction boundary instead of the 16-bit field.
/// Checks every emitted TOC16 relocation in a big-endian ppc64 executable
/// that calls through a PLT stub sits at the field (offset % 4 == 2).
#[test]
fn pr_6590_ppc64_emit_relocs_toc16_offsets_name_the_field() {
    if !have(&["powerpc64-linux-gnu-gcc", "qemu-ppc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let src = t.path("hello.c");
    std::fs::write(&src, "#include <stdio.h>\nint main (void) { puts (\"hi\"); return 0; }\n").unwrap();
    let exe = t.path("hello");
    assert_success(&b07_driver(&t, "powerpc64-linux-gnu-gcc", &["-Wl,--emit-relocs"], &[&src], &exe));
    let relocs = readelf_stdout(&["-rW"], &exe);
    let mut seen = 0;
    for line in relocs.lines().filter(|line| line.contains("R_PPC64_TOC16")) {
        let offset = u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap();
        assert_eq!(offset % 4, 2, "{line}");
        seen += 1;
    }
    assert!(seen > 0, "{relocs}");
    let result = qemu_run("qemu-ppc64-static", "/usr/powerpc64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "hi\n");
}

/// PR ld/6643: an import `.def` file naming a DLL with a non-`.dll`
/// extension (`WINSPOOL.DRV`) produced an image that loads `WINSPOOL.dll`.
/// Checks the import directory names `WINSPOOL.DRV`.
#[test]
fn pr_6643_def_imports_keep_non_dll_extension() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "main.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup:\n call ClosePrinter\n ret\n",
    );
    write(&t, "winspool.def", "IMPORTS\n\tClosePrinter = WINSPOOL.DRV.ClosePrinter\n");
    let exe = t.path("main.exe");
    assert_success(&ld(&["-m", "i386pep"], &[&object, &t.path("winspool.def")], &exe));
    let headers = objdump(&["-p"], &exe);
    let names: Vec<_> = headers.lines().filter_map(|line| line.trim().strip_prefix("DLL Name: ")).collect();
    assert_eq!(names, ["WINSPOOL.DRV"], "{headers}");
    assert!(headers.contains("ClosePrinter"), "{headers}");
}

/// ARMv4T objects (`-march=armv4t`) assembled for the EABI.
fn b07_armv4t(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "arm-linux-gnueabihf-as", &["-march=armv4t"], name, source)
}

/// PR ld/6726: `--gc-sections` with ARM/Thumb interworking and an
/// unreferenced `.data` in the ARM object hit an assertion in ldlang.c.
/// Checks the link succeeds, `.data` is collected and the ARM-to-Thumb call
/// returns the Thumb function's value under qemu.
#[test]
fn pr_6726_gc_sections_with_thumb_interworking() {
    if !have(&["arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let arm = b07_armv4t(
        &t,
        "first.s",
        "\t.data\n\t.align 2\n\t.global FirstSectionCode\nFirstSectionCode:\n\t.word 1, 2, 3\n\
         \t.text\n\t.arm\n\t.global _start\n_start:\n\tbl f\n\tmov r7, #1\n\tsvc #0\n",
    );
    let thumb = b07_armv4t(
        &t,
        "second.s",
        "\t.text\n\t.thumb\n\t.global f\n\t.type f, %function\n\t.thumb_func\nf:\n\tmov r0, #10\n\tbx lr\n",
    );
    let exe = t.path("prog");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "--gc-sections"], &[&arm, &thumb], &exe));
    let sections = readelf_stdout(&["-SW"], &exe);
    assert!(!sections.contains(" .data "), "{sections}");
    let result = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(result.status.code(), Some(10));
}

/// PR ld/6727: with `--gc-sections`, Thumb interworking and a section
/// placed (`-Tdata`) before `-Ttext`, the interworking stubs were all
/// zeros.
/// Checks ARM->Thumb and Thumb->ARM calls on ARMv4T run correctly and the
/// referenced code section survives garbage collection.
#[test]
fn pr_6727_interworking_stubs_with_section_start_before_ttext() {
    if !have(&["arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let arm = b07_armv4t(
        &t,
        "first.s",
        "\t.data\n\t.align 2\n\t.global FirstSectionCode\nFirstSectionCode:\n\t.word 10, 20, 30\n\
         \t.section .VhaInit,\"ax\",%progbits\n\t.arm\n\t.global vha\nvha:\n\tmov r0, #0\n\tbx lr\n\
         \t.text\n\t.arm\n\t.global _start\n_start:\n\tldr r1, =FirstSectionCode\n\tldr r4, =vha\n\
         \tbl f\n\tmov r7, #1\n\tsvc #0\n\
         \t.global af\n\t.type af, %function\naf:\n\tstmdb sp!, {lr}\n\tldmia sp!, {lr}\n\
         \tldr r0, [r1, #4]\n\tbx lr\n\t.ltorg\n",
    );
    let thumb = b07_armv4t(
        &t,
        "third.s",
        "\t.text\n\t.thumb\n\t.global f\n\t.type f, %function\n\t.thumb_func\n\
         f:\n\tpush {lr}\n\tbl af\n\tpop {r1}\n\tbx r1\n",
    );
    let exe = t.path("prog");
    let args = ["-m", "armelf_linux_eabi", "--gc-sections", "-Tdata", "0x20000000", "-Ttext", "0x20080000"];
    assert_success(&ld(&args, &[&arm, &thumb], &exe));
    let sections = readelf_stdout(&["-SW"], &exe);
    assert!(sections.contains(".VhaInit"), "{sections}");
    let result = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(result.status.code(), Some(20));
}

/// PR ld/6748: `arm-linux-ld -r` with a `-T` script of symbol assignments
/// (the kernel's modversions `__crc_*` file) segfaulted in
/// elf32_arm_output_arch_local_syms.
/// Checks the relocatable link succeeds and carries the absolute symbols.
#[test]
fn pr_6748_arm_relocatable_link_with_assignment_script() {
    if !have(&["arm-linux-gnueabihf-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-O2"],
        "main.c",
        "int system_state;\nint reset_devices (void) { return system_state; }\n\
         void caller (void) { reset_devices (); }\n",
    );
    write(&t, "main.ver", "__crc_system_state = 0x2288378f ;\n__crc_reset_devices = 0xc2e587d1 ;\n");
    let out = t.path("main-r.o");
    let result = ld(&["-EL", "-m", "armelf_linux_eabi", "-r", "-T"], &[&t.path("main.ver"), &object], &out);
    assert_success(&result);
    assert!(readelf_stdout(&["-h"], &out).contains("REL (Relocatable file)"));
    assert_eq!(b07_sym(&out, "__crc_system_state"), 0x2288378f);
    assert_eq!(b07_sym(&out, "__crc_reset_devices"), 0xc2e587d1);
    assert!(nm(&[], &out).contains(" T reset_devices"));
}

/// PR ld/6888: an undefined reference through a PowerPC EABI small-data
/// relocation (`R_PPC_EMB_SDA21`) crashed ld after an assertion.
/// Checks the link fails with an ordinary undefined-reference diagnostic.
#[test]
fn pr_6888_ppc_eabi_sdata_undefined_reference_is_diagnosed() {
    if !have(&["powerpc-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let source = "extern int i;\nvoid f (void) { i = 1; }\n";
    let object = cc(&t, "powerpc-linux-gnu-gcc", &["-meabi", "-msdata=eabi"], "test.c", source);
    assert!(readelf_stdout(&["-rW"], &object).contains("R_PPC_EMB_SDA21"));
    let stderr = rejected(&ld(&["-m", "elf32ppclinux"], &[&object], &t.path("test")));
    assert!(stderr.contains("undefined reference to `i'"), "{stderr}");
}

/// PR ld/6924: ld could not read DWARF 3 line tables when locating the
/// source line of an undefined reference ("found dwarf version '3', this
/// reader only handles version 2").
/// Checks a `-gdwarf-3` object's undefined reference is reported with its
/// file and line and without a DWARF error.
#[test]
fn pr_6924_undefined_reference_line_from_dwarf3() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-gdwarf-3"],
        "undef.c",
        "extern int undefined_thing (void);\n\nint\nmain (void)\n{\n  return undefined_thing ();\n}\n",
    );
    let result = b07_driver(&t, "gcc", &[], &[&object], &t.path("undef"));
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success());
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert!(stderr.contains("undefined reference to `undefined_thing'"), "{stderr}");
    assert!(stderr.contains("undef.c:6"), "{stderr}");
    assert!(!stderr.to_lowercase().contains("dwarf error"), "{stderr}");
}

/// PR ld/6744: `--export-dynamic` silently did nothing for PE executables;
/// the fix made ld warn that it is unsupported there and suggest
/// `--export-all-symbols`.
/// Checks the option is either honoured (the symbol is exported) or
/// diagnosed, never silently dropped.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 6744): -m i386pep --export-dynamic silently ignored (GNU warns, suggests --export-all-symbols)"]
fn pr_6744_pe_export_dynamic_is_not_silently_ignored() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "ed.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup:\n ret\n.globl exported_fn\nexported_fn:\n ret\n",
    );
    let exe = t.path("ed.exe");
    let result = ld(&["-m", "i386pep", "--export-dynamic"], &[&object], &exe);
    let stderr = no_crash(&result);
    let exported = result.status.success() && objdump(&["-p"], &exe).contains("exported_fn");
    assert!(exported || stderr.contains("--export-dynamic"), "{stderr}");
}

/// PR ld/6833: with a 2 MiB maximum page size the first writable segment
/// was given a file offset equal to its address, inserting a whole
/// MAXPAGESIZE of zeros between `.eh_frame` and `.ctors` in the file.
/// Checks (`-z norelro`) that the RW segment's file offset follows the
/// preceding read-only segment closely rather than being padded out by a
/// max page (code keeps its own file pages under `-z separate-code`).
#[test]
fn pr_6833_no_max_page_file_gap_before_first_writable_segment() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let src = t.path("prog.c");
    let program = "#include <stdio.h>\nint counter = 41;\n\
                   int main (void) { printf (\"%d\\n\", ++counter); return 0; }\n";
    std::fs::write(&src, program).unwrap();
    for extra in [&[][..], &["-Wl,-z,noseparate-code"]] {
        let exe = t.path("prog");
        let args = [&["-Wl,-z,max-page-size=0x200000", "-Wl,-z,norelro"][..], extra].concat();
        assert_success(&b07_driver(&t, "gcc", &args, &[&src], &exe));
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "42\n", "{extra:?}");
        let loads = b07_loads(&exe);
        for pair in loads.windows(2) {
            let ((prev_offset, prev_filesz, prev_exec), (offset, _, exec)) = (pair[0], pair[1]);
            // -z separate-code gives code file pages of its own.
            if (prev_exec || exec) && extra.is_empty() {
                continue;
            }
            let gap = offset - (prev_offset + prev_filesz);
            assert!(gap < 0x1000, "{extra:?}: {gap:#x}-byte gap:\n{}", readelf_stdout(&["-lW"], &exe));
        }
    }
}

/// Like PR ld/6833 for a PIE: `-z max-page-size=0x200000 -z noseparate-code`
/// (with and without RELRO) must not pad the file with megabytes of zeros
/// between segments, and the program must still run.
#[test]
fn pie_with_huge_pages_has_no_max_page_file_padding() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let src = t.path("prog.c");
    std::fs::write(
        &src,
        "#include <stdio.h>\nint counter = 41;\nint main (void) { printf (\"%d\\n\", ++counter); return 0; }\n",
    )
    .unwrap();
    for relro in ["-Wl,-z,relro", "-Wl,-z,norelro"] {
        let exe = t.path("prog");
        let args = ["-pie", "-fPIE", "-Wl,-z,max-page-size=0x200000", "-Wl,-z,noseparate-code", relro];
        assert_success(&b07_driver(&t, "gcc", &args, &[&src], &exe));
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "42\n", "{relro}");
        let size = std::fs::metadata(&exe).unwrap().len();
        assert!(size < 0x10_0000, "{relro}: {size:#x}-byte file:\n{}", readelf_stdout(&["-lW"], &exe));
    }
}

/// `(p_offset, p_filesz, executable)` of every PT_LOAD, from `readelf -lW`.
fn b07_loads(file: &Path) -> Vec<(u64, u64, bool)> {
    let program_headers = readelf_stdout(&["-lW"], file);
    program_headers
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            let hex = |field: &str| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
            (hex(fields[1]), hex(fields[4]), fields[6..].contains(&"E"))
        })
        .collect()
}
