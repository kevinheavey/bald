//! Batch b36: GNU ld PRs 29843-30493.

use super::*;

/// The bytes of `section` in `file`, from `objdump -s -j <section>`.
fn b36_section_bytes(file: &Path, section: &str) -> Vec<u8> {
    let dump = objdump(&["-s", "-j", section], file);
    let mut bytes = Vec::new();
    for line in dump.lines() {
        let Some(rest) = line.strip_prefix(' ') else { continue };
        let Some(space) = rest.find(' ') else { continue };
        if u64::from_str_radix(&rest[..space], 16).is_err() {
            continue;
        }
        // Four groups of up to eight hex digits, then the ASCII column.
        let hex: String = rest[space + 1..].chars().take(35).collect();
        for group in hex.split_whitespace() {
            for i in (0..group.len()).step_by(2) {
                bytes.push(u8::from_str_radix(&group[i..i + 2], 16).unwrap());
            }
        }
    }
    bytes
}

/// The value `nm` gives `symbol` in `file`.
fn b36_symbol(file: &Path, symbol: &str) -> u64 {
    let listing = nm(&[], file);
    let line = listing
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("no {symbol} in:\n{listing}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// A hex field of `objdump -p` output (`AddressOfEntryPoint`, `ImageBase`).
fn b36_pe_field(headers: &str, field: &str) -> u64 {
    let line = headers.lines().find(|line| line.starts_with(field)).unwrap_or_else(|| panic!("{field}:\n{headers}"));
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
}

/// PR ld/29851: `-z ibtplt` PLT entries used MPX `bnd jmp`, which the x86-64
/// psABI no longer has. Checks the IBT PLT has `endbr64` and no BND prefix.
#[test]
fn pr_29851_ibt_plt_has_no_bnd_prefix() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-fPIC", "-O2"],
        "a.c",
        "#include <string.h>\nint f(char **argv) { return strcmp(argv[0], \"pes\") == 0; }\n",
    );
    let lib = t.path("libfoo.so");
    assert_success(&ld(&["-shared", "-z", "ibtplt"], &[&object], &lib));
    let plt = objdump(&["-d", "-j", ".plt", "-j", ".plt.sec"], &lib);
    assert!(plt.contains("endbr64"), "{plt}");
    assert!(plt.contains("jmp    *"), "{plt}");
    assert!(!plt.contains("bnd"), "{plt}");
}

/// PR ld/29852: `-R` (`--just-symbols`) of a 32-bit ARM executable with TLS
/// sections and global TLS symbols crashed ld in `cmse_scan`.
/// Checks the link succeeds and the header holds the executable's addresses.
#[test]
fn pr_29852_arm_just_symbols_of_executable_with_tls() {
    if !have(&["arm-linux-gnueabihf-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-mthumb", "-mcpu=cortex-m7", "-mfpu=fpv5-d16", "-mfloat-abi=hard", "-O1"];
    let app = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &flags,
        "app.c",
        "__thread int tls_a = 5;\n__thread int tls_b;\nint flash_start = 1;\n\
         int app_entry(void) { return flash_start; }\n",
    );
    let exe = t.path("app.exe");
    assert_success(&ld(&["-e", "app_entry"], &[&app], &exe));
    let header = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &flags,
        "hdr.c",
        "extern int flash_start; extern int app_entry(void);\n\
         struct h { void *a; void *b; } bin_img_image_header = { &flash_start, (void *)app_entry };\n",
    );
    let image = t.path("img.exe");
    let just_symbols = format!("--just-symbols={}", exe.display());
    assert_success(&ld(&["-e", "bin_img_image_header", &just_symbols], &[&header], &image));
    let data = b36_section_bytes(&image, ".data");
    let word = |i: usize| u64::from(u32::from_le_bytes(data[i..i + 4].try_into().unwrap()));
    assert_eq!(word(0), b36_symbol(&exe, "flash_start"), "{data:02x?}");
    assert_eq!(word(4), b36_symbol(&exe, "app_entry"), "{data:02x?}");
}

/// PR ld/29861: an output section `TYPE` could not override the NOBITS type
/// of its input sections; the documented fix is to lead with untyped data.
/// Checks `(TYPE = SHT_PROGBITS) { BYTE(1); *(.foobar) }` makes a PROGBITS
/// section holding the byte and the zero-filled input in the file.
#[test]
fn pr_29861_output_section_type_with_leading_data_overrides_nobits() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "fb.s",
        ".text\n.globl _start\n_start: ret\n.section .foobar, \"aw\", @nobits\nzb: .fill 1024, 1, 0\n",
    );
    write(
        &t,
        "fb.ld",
        "SECTIONS { .text : { *(.text) } .foobar . (TYPE = SHT_PROGBITS) : { BYTE(1); *(.foobar); } }\n",
    );
    let out = t.path("fb");
    assert_success(&ld(&["-T", t.path("fb.ld").to_str().unwrap()], &[&object], &out));
    let sections = readelf_stdout(&["-SW"], &out);
    let line = sections.lines().find(|line| line.contains(" .foobar ")).expect(".foobar");
    assert!(line.contains("PROGBITS"), "{line}");
    assert!(line.contains(" 000401 "), "{line}");
    let bytes = b36_section_bytes(&out, ".foobar");
    assert_eq!(bytes.len(), 0x401, "{line}");
    assert_eq!(bytes[0], 1);
    assert!(bytes[1..].iter().all(|&b| b == 0));
}

/// PR ld/30079: `SORT_BY_NAME(*)` sorting input files by name aborted in
/// `compare_section` when one file contributed several matching sections.
/// Checks files come in name order and each file's sections in input order.
#[test]
fn pr_30079_sort_by_file_name_with_several_sections_per_file() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let mut objects = Vec::new();
    for n in ["2", "1"] {
        let source = format!(
            ".section .text.b,\"ax\"\nb{n}: .long {n}\n.section .text.a,\"ax\"\na{n}: .long {n}\n\
             .data\ndata{n}: .long 0\n"
        );
        objects.push(gas(&t, "as", &[], &format!("sf{n}.s"), &source));
    }
    write(
        &t,
        "sf.t",
        "SECTIONS\n{\n  .text : { SORT_BY_NAME(*)(.text*) }\n  .data : { *(.data*) }\n  /DISCARD/ : { *(*) }\n}\n",
    );
    let out = t.path("sf");
    let inputs: Vec<&Path> = objects.iter().map(PathBuf::as_path).collect();
    assert_success(&ld(&["-T", t.path("sf.t").to_str().unwrap()], &inputs, &out));
    let order = ["b1", "a1", "b2", "a2"].map(|name| b36_symbol(&out, name));
    assert!(order.windows(2).all(|pair| pair[0] < pair[1]), "{order:x?}");
    assert!(b36_symbol(&out, "data2") < b36_symbol(&out, "data1"));
}

/// PR ld/30155: an `INSERT BEFORE` script naming the first output section of
/// a later `-T` script crashed ld and lost the inserted statements.
/// Checks the link succeeds and the inserted section keeps its contents.
#[test]
fn pr_30155_insert_before_first_section_of_later_script() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "t.s", ".text\nnop\n.data\n.long 0x12345678\n");
    write(&t, "t1.ld", "SECTIONS {\n a : {\n b = .;\n *(.data)\n }\n}\nINSERT BEFORE .text.start\n");
    write(&t, "t2.ld", "SECTIONS {\n a = .;\n .text.start 0 : { c = .; }\n}\n");
    let out = t.path("t.out");
    let (t1, t2) = (t.path("t1.ld"), t.path("t2.ld"));
    assert_success(&ld(&["-T", t1.to_str().unwrap(), "-T", t2.to_str().unwrap()], &[&object], &out));
    assert_eq!(b36_section_bytes(&out, "a"), [0x78, 0x56, 0x34, 0x12]);
    let sections = readelf_stdout(&["-SW"], &out);
    let line = sections.lines().find(|line| line.contains("] a ")).expect("section a");
    let fields: Vec<&str> = line[line.find("] a ").unwrap() + 2..].split_whitespace().collect();
    let address = u64::from_str_radix(fields[2], 16).unwrap();
    assert_eq!(b36_symbol(&out, "b"), address, "{line}");
    assert_eq!(b36_symbol(&out, "c"), 0);
}

/// PR ld/30198: an x86-64 COFF object in an ELF link hit a BFD assertion and
/// a segfault in the COFF relocation code.
/// Checks the link fails with a diagnostic naming the COFF object.
#[test]
fn pr_30198_coff_object_in_elf_link_is_rejected() {
    if !elf_x86_64_host() || !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let coff = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "co.s",
        ".text\n.globl a\na: ret\n.section .pdata,\"dr\"\n.rva a\n.rva a\n.long 0\n",
    );
    let elf = gas(&t, "as", &[], "el.s", ".globl _start\n_start: call a\nret\n");
    let stderr = rejected(&ld(&["-m", "elf_x86_64"], &[&elf, &coff], &t.path("out")));
    assert!(stderr.contains("co.o"), "{stderr}");
}

/// PR ld/30259: RISC-V `la` (a GOT reference) in a non-alloc section,
/// reached by a `j` from `.text`, hit an assertion and a segfault.
/// Checks the link ends without a crash.
#[test]
fn pr_30259_riscv_got_reference_in_non_alloc_section() {
    if !have(&["riscv64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fPIE"],
        "test.s",
        ".text\n.global _start\n_start:\n\tj head\n\n.section code\nhead:\n    la t0, _exit_here\n\
         _exit_here:\n     ret\n",
    );
    no_crash(&ld(&["-pie"], &[&object], &t.path("test")));
}

/// PR ld/30281: an LTO shared library with a `symver` alias of a function
/// that is also given its default version failed with a multiple definition
/// of `foo@GLIBC_2.2.5`.
/// Checks the upstream testcase links and exports both names.
#[test]
fn pr_30281_lto_symver_alias_with_version_script() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "pr30281.c",
        "extern __inline __attribute__((__gnu_inline__)) void foo(void) {}\n\
         __attribute__((__symver__(\"foo@GLIBC_2.2.5\")))\nint __collector_foo_2_2(void) {}\nvoid foo(void) {}\n",
    );
    write(&t, "pr30281.t", "GLIBC_2.2.5 {\n  global:\n    foo;\n};\n");
    let lib = t.path("pr30281.so");
    let out = driver(&t, "gcc")
        .args(["-shared", "-Wl,--version-script,pr30281.t", "-O2", "-fPIC", "-flto-partition=max", "-flto=2"])
        .arg("pr30281.c")
        .arg("-o")
        .arg(&lib)
        .output()
        .unwrap();
    assert_success(&out);
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym.contains(" foo@GLIBC_2.2.5"), "{dynsym}");
    assert!(dynsym.contains(" __collector_foo_2_2"), "{dynsym}");
}

/// PR ld/29998: an LTO MinGW link crashed generating base relocations when
/// libgcc's `___chkstk_ms` (needed by a 4 KiB frame) was pulled in only
/// after the LTO code was generated. GCC's PE LTO plugin is not driven by
/// Bald, so the bitcode comes from clang.
/// Checks the link succeeds and the calls reach `___chkstk_ms` and `test1`.
#[test]
fn pr_29998_pe_lto_pulls_chkstk_from_libgcc_late() {
    if !have(&["clang", "llvm-ar", "x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let target = ["-target", "x86_64-w64-mingw32", "-flto"];
    let test1 = cc(&t, "clang", &target, "test1.c", "void test1(void) {}\n");
    let test2 = cc(&t, "clang", &target, "test2.c", "void test1(void);\nvoid test2(void) { char a[4096]; test1(); }\n");
    let archive = t.path("libtest.a");
    checked(Command::new("llvm-ar").arg("csrDT").arg(&archive).arg(&test1));
    let libgcc = checked(Command::new("x86_64-w64-mingw32-gcc").arg("-print-libgcc-file-name"));
    let libgcc = PathBuf::from(String::from_utf8_lossy(&libgcc.stdout).trim());
    let exe = t.path("test.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "test2"], &[&test2, &archive, &libgcc], &exe));
    let disassembly = objdump(&["-d"], &exe);
    assert!(disassembly.contains("<___chkstk_ms>:"), "{disassembly}");
    assert!(disassembly.contains("call") && disassembly.contains("<___chkstk_ms>\n"), "{disassembly}");
    assert!(disassembly.contains("<test1>\n"), "{disassembly}");
}

/// PR ld/30300: with LTO, a PE link using the default entry point
/// (`mainCRTStartup`, `WinMainCRTStartup`, `DllMainCRTStartup`) let the
/// compiler drop it and wrote a zero AddressOfEntryPoint. GCC's PE LTO
/// plugin is not driven by Bald, so the bitcode comes from clang.
/// Checks the entry point is the default entry function.
#[test]
fn pr_30300_pe_lto_keeps_default_entry_point() {
    if !have(&["clang"]) {
        return;
    }
    let t = TestDir::new();
    let cases = [
        ("cui", "mainCRTStartup", "int mainCRTStartup(void) { return 0; }\n", &[][..], "cui.exe"),
        (
            "gui",
            "WinMainCRTStartup",
            "int WinMainCRTStartup(void) { return 0; }\n",
            &["--subsystem", "windows"][..],
            "gui.exe",
        ),
        (
            "dll",
            "DllMainCRTStartup",
            "int DllMainCRTStartup(void *a, unsigned b, void *c) { return 1; }\nint exported(void) { return 3; }\n",
            &["--dll"][..],
            "lib.dll",
        ),
    ];
    for (stem, entry, source, flags, output) in cases {
        let object = cc(&t, "clang", &["-target", "x86_64-w64-mingw32", "-flto", "-O2"], &format!("{stem}.c"), source);
        let image = t.path(output);
        let args = [&["-m", "i386pep"][..], flags].concat();
        assert_success(&ld(&args, &[&object], &image));
        let headers = objdump(&["-p"], &image);
        let rva = b36_pe_field(&headers, "AddressOfEntryPoint");
        assert_ne!(rva, 0, "{output}");
        assert_eq!(b36_pe_field(&headers, "ImageBase") + rva, b36_symbol(&image, entry), "{output}");
    }
}

/// PR ld/30354: with `--gc-sections` and `--cmse-implib`, a file whose code
/// is reached only from a `cmse_nonsecure_entry` function kept its code but
/// lost its debug info; the default script also lacked `.gnu.sgstubs`.
/// Checks the secure gateway section, the callee and its DWARF unit survive.
#[test]
fn pr_30354_cmse_entry_callee_keeps_debug_info_under_gc() {
    if !have(&["arm-linux-gnueabihf-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let flags =
        ["-mcpu=cortex-m33", "-mthumb", "-mfloat-abi=soft", "-g", "-mcmse", "-ffunction-sections", "-fdata-sections"];
    let gcc = "arm-linux-gnueabihf-gcc";
    let bar = cc(&t, gcc, &flags, "bar.c", "int bar() {\n    return 42;\n}\n");
    let main_source = "int main() {\n    return 0;\n}\nvoid _exit (int status) {\n    while(1);\n}\n";
    let main = cc(&t, gcc, &flags, "main.c", main_source);
    let foo = cc(
        &t,
        gcc,
        &flags,
        "foo.c",
        "int bar();\n__attribute__((cmse_nonsecure_entry))\nint foo() {\n    return bar();\n}\n",
    );
    let exe = t.path("test.elf");
    let implib = format!("--out-implib={}", t.path("nsc.o").display());
    let args = ["-e", "main", "-static", "--gc-sections", "--cmse-implib", &implib];
    assert_success(&ld(&args, &[&bar, &main, &foo], &exe));
    let sections = readelf_stdout(&["-SW"], &exe);
    assert!(sections.contains(" .gnu.sgstubs "), "{sections}");
    b36_symbol(&exe, "bar");
    let info = readelf_stdout(&["--debug-dump=info"], &exe);
    assert!(info.contains("bar.c"), "{info}");
    assert!(info.contains("foo.c"), "{info}");
    assert!(nm(&[], &t.path("nsc.o")).contains(" foo"));
}

/// PR ld/30004: `--exclude-all-symbols` on a PE executable still produced an
/// empty export table named after the output file.
/// Checks the image has no `.edata` and a zero export directory.
#[test]
fn pr_30004_pe_exclude_all_symbols_writes_no_export_table() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "x86_64-w64-mingw32-gcc", &[], "e.c", "int empty(void) { return 0; }\n");
    let sys = t.path("e.sys");
    let args = ["-m", "i386pep", "-pie", "-e", "empty", "--subsystem", "native", "--exclude-all-symbols"];
    assert_success(&ld(&args, &[&object], &sys));
    let headers = objdump(&["-p", "-h"], &sys);
    assert!(!headers.lines().any(|line| line.split_whitespace().nth(1) == Some(".edata")), "{headers}");
    assert!(!headers.contains("There is an export table"), "{headers}");
    let export = headers.lines().find(|line| line.contains("Export Directory")).expect("export directory entry");
    assert!(export.trim_start().starts_with("Entry 0 0000000000000000 00000000"), "{export}");
}

/// PR ld/30063: linking an archive of i386 COFF objects into an ELF
/// i386 library gave misleading undefined-reference errors instead of
/// saying which input was not an ELF object.
/// Checks the link fails cleanly and the diagnostic names the bad member.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 30063): archive of foreign (COFF) members: error doesn't name the archive/member"]
fn pr_30063_archive_of_foreign_objects_names_the_member() {
    if !have(&["x86_64-w64-mingw32-as", "ar"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "acos.s", ".text\n.globl _acos\n_acos: call __errno\nret\n");
    let member = t.path("acos.O");
    checked(Command::new("x86_64-w64-mingw32-as").arg("--32").arg(t.path("acos.s")).arg("-o").arg(&member));
    let archive = t.path("libm.a");
    checked(Command::new("ar").arg("rcS").arg(&archive).arg(&member));
    let out = ld(&["-m", "elf_i386", "-shared", "--whole-archive"], &[&archive], &t.path("l.so"));
    let stderr = rejected(&out);
    assert!(!stderr.contains("undefined"), "{stderr}");
    assert!(stderr.contains("acos.O") || stderr.contains("libm.a"), "{stderr}");
}

/// PR ld/30343: with LTO, the `_pei386_runtime_relocator` reference that ld
/// adds for runtime pseudo-relocations was not reported to the compiler, so
/// the definition was dropped and the link failed. GCC's PE LTO plugin is
/// not driven by Bald, so the bitcode comes from clang.
/// Checks the link succeeds, keeping the relocator and a pseudo-reloc list.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 30343): PE LTO drops bitcode _pei386_runtime_relocator -> auto-import error"]
fn pr_30343_pe_lto_keeps_pseudo_reloc_runtime_relocator() {
    if !have(&["clang"]) {
        return;
    }
    let t = TestDir::new();
    let target = ["-target", "x86_64-w64-mingw32"];
    let arr = cc(&t, "clang", &target, "arr.c", "int arr[2] = { 1, 2 };\n");
    let dll = t.path("arr.dll");
    assert_success(&ld(&["-m", "i386pep", "--dll", "-e", "0", "--export-all-symbols"], &[&arr], &dll));
    let lto = ["-target", "x86_64-w64-mingw32", "-Os", "-flto"];
    let startup = cc(
        &t,
        "clang",
        &lto,
        "startup.c",
        "extern void _pei386_runtime_relocator(void);\nextern int main();\nint __main() { return 0; }\n\
         __attribute__((noinline)) static int _mainCRTStartup(void) {\n\
         _pei386_runtime_relocator();\n  return main();\n}\n\
         __attribute__((used)) int mainCRTStartup(void) { return _mainCRTStartup(); }\n",
    );
    let relocator = cc(&t, "clang", &lto, "pseudo-reloc.c", "void _pei386_runtime_relocator(void) { }\n");
    let main = cc(&t, "clang", &lto, "main.c", "extern int arr[];\nint main() {\n  return arr[1];\n}\n");
    let exe = t.path("test.exe");
    assert_success(&ld(&["-m", "i386pep"], &[&startup, &relocator, &main, &dll], &exe));
    b36_symbol(&exe, "_pei386_runtime_relocator");
    assert!(b36_symbol(&exe, "__RUNTIME_PSEUDO_RELOC_LIST__") < b36_symbol(&exe, "__RUNTIME_PSEUDO_RELOC_LIST_END__"));
}
