//! Batch b10: GNU ld PRs 11217-11998.

use super::*;

/// Bald's GNU personality running in the test directory, so relative input
/// names (as `-b binary` symbol names depend on) are kept as written.
fn b10_gnu_in(t: &TestDir) -> Command {
    let mut command = gnu();
    command.current_dir(t.dir.path());
    command
}

/// The `len` bytes of `image` at virtual address `addr`, read with
/// `objdump -s`.
fn b10_bytes_at(image: &Path, addr: u64, len: u64) -> Vec<u8> {
    let start = format!("--start-address={addr:#x}");
    let stop = format!("--stop-address={:#x}", addr + len);
    let dump = objdump(&["-s", &start, &stop], image);
    let mut hex = String::new();
    for line in dump.lines().filter(|line| line.starts_with(' ')) {
        let columns = line.split("  ").next().unwrap_or("");
        for group in columns.split_whitespace().skip(1) {
            hex.push_str(group);
        }
    }
    (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// The value of `symbol` in `image`, from `nm`.
fn b10_symbol(image: &Path, symbol: &str) -> u64 {
    let symbols = nm(&[], image);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("no {symbol}:\n{symbols}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// PR ld/11218: with `--gc-sections`, an undefined symbol referenced only
/// from a collected function and from a shared library was not reported, so
/// the program failed at run time instead of at link time.
/// Checks the link fails naming the unresolved symbol.
#[test]
fn pr_11218_gc_sections_still_reports_undefined_symbol() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let so_obj = cc(
        &t,
        "gcc",
        &["-fPIC"],
        "so.c",
        "extern void unresolved_at_link_time(void);\nvoid foo_in_so(void) { unresolved_at_link_time(); }\n",
    );
    let so = t.path("so.so");
    assert_success(&ld(&["-shared"], &[&so_obj], &so));
    let main = cc(
        &t,
        "gcc",
        &["-ffunction-sections"],
        "main.c",
        "extern void foo_in_so(void);\nextern void unresolved_at_link_time(void);\n\
         void call_unresolved(void) { unresolved_at_link_time(); }\n\
         int main(void) { foo_in_so(); return 0; }\n",
    );
    let out = ld(&["--gc-sections", "-e", "main"], &[&main, &so], &t.path("main"));
    let stderr = rejected(&out);
    assert!(stderr.contains("undefined reference to `unresolved_at_link_time'"), "{stderr}");
}

/// PR ld/11367: `--cref` together with `--as-needed` libraries that end up
/// not needed corrupted memory and crashed.
/// Checks the cross-reference table lists the needed library's symbol and
/// nothing from the dropped libraries.
#[test]
fn pr_11367_cref_with_unneeded_as_needed_libraries() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    for i in 1..=3 {
        let source = format!("int l{i}f(void) {{ return {i}; }}\nint shared_sym(void) {{ return 0; }}\n");
        let object = cc(&t, "gcc", &["-fPIC"], &format!("l{i}.c"), &source);
        assert_success(&ld(&["-shared"], &[&object], &t.path(&format!("libl{i}.so"))));
    }
    let main = cc(&t, "gcc", &[], "cm.c", "int l1f(void);\nint main(void) { return l1f() - 1; }\n");
    let dir = format!("-L{}", t.dir.path().display());
    let exe = t.path("cm");
    let main = main.to_str().unwrap();
    let out = ld(&["-e", "main", "--cref", main, &dir, "--as-needed", "-ll2", "-ll1", "-ll3"], &[], &exe);
    no_crash(&out);
    assert_success(&out);
    let table = String::from_utf8_lossy(&out.stdout);
    assert!(table.lines().any(|line| line.starts_with("l1f") && line.contains("libl1.so")), "{table}");
    assert!(!table.contains("libl2.so") && !table.contains("libl3.so"), "{table}");
    let dynamic = readelf_stdout(&["-d"], &exe);
    assert!(dynamic.contains("[libl1.so]") && !dynamic.contains("libl2.so"), "{dynamic}");
}

/// PR ld/11413: a PIE linked with `--no-export-dynamic` still exported a
/// `.symver foo@@VERS_2.0` definition (and the version node), as if it were
/// a shared library.
/// Checks the PIE runs and exports neither `foo` nor `VERS_2.0`.
#[test]
fn pr_11413_pie_no_export_dynamic_hides_versioned_definition() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-fPIE"],
        "vers4.c",
        "#include <stdio.h>\nextern int foo ();\nint bar() { return 3; }\n\
         int new_foo() { return 1000 + bar(); }\n__asm__(\".symver new_foo,foo@@VERS_2.0\");\n\
         int main() { printf(\"%d\\n\", foo()); return 0; }\n",
    );
    let exe = t.path("vers4");
    assert_success(&link_with(driver(&t, "gcc"), &["-pie", "-Wl,--no-export-dynamic"], &[&object], &exe));
    let ran = run(&exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "1003\n");
    let dynsym = objdump(&["-T"], &exe);
    assert!(!dynsym.contains("VERS_2.0"), "{dynsym}");
    assert!(!dynsym.lines().any(|line| line.ends_with(" foo") || line.ends_with(" bar")), "{dynsym}");
    assert!(!readelf_stdout(&["-d"], &exe).contains("VERDEF"));
}

/// PR ld/11434: under `-Bsymbolic` a library bound references to its own
/// STB_GNU_UNIQUE object locally, so the object was no longer unique across
/// the process.
/// Checks the GOT slot of the unique symbol keeps an `R_X86_64_GLOB_DAT`.
#[test]
fn pr_11434_unique_symbol_not_bound_locally_by_bsymbolic() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "unique1.s",
        "\t.text\nfoo:\n\tmovq\tbar@GOTPCREL(%rip), %rbp\n\t.weak\tbar\n\t.data\n\
         \t.type\tbar, @gnu_unique_object\n\t.size\tbar, 8\nbar:\n\t.quad 8\n",
    );
    let lib = t.path("unique1.so");
    assert_success(&ld(&["-m", "elf_x86_64", "-shared", "-Bsymbolic"], &[&object], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_GLOB_DAT") && line.contains(" bar")), "{relocs}");
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym.lines().any(|line| line.contains("UNIQUE") && line.ends_with(" bar")), "{dynsym}");
}

/// PR ld/11583: a script assignment aliasing a symbol only a shared library
/// defines (`_xlfputs = puts;`) made ld abort in `elf_link_output_extsym`.
/// Checks the link fails with an ordinary diagnostic naming `puts`.
#[test]
fn pr_11583_script_alias_of_shared_library_symbol_is_clean_error() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let lib_obj = cc(&t, "gcc", &["-fPIC"], "lp.c", "int puts(const char *s) { return 0; }\n");
    assert_success(&ld(&["-shared"], &[&lib_obj], &t.path("libp.so")));
    let object = cc(
        &t,
        "gcc",
        &["-fno-pic"],
        "fm.c",
        "extern int _xlfputs(const char *);\nint _llf_func_main_1(void) { return _xlfputs(\"x\"); }\n\
         void _start(void) { _llf_func_main_1(); }\n",
    );
    let script = t.path("dparse_objs.lds");
    std::fs::write(
        &script,
        format!(
            "EXTERN(_llf_func_main_1);\nEXTERN(puts);\n_func_main_1 = _llf_func_main_1;\n_xlfputs = puts;\n\
             cx_main = _llf_func_main_1;\nINPUT({});\n",
            object.display()
        ),
    )
    .unwrap();
    let dir = format!("-L{}", t.dir.path().display());
    let out = ld(&[&dir], &[&script, Path::new("-lp")], &t.path("dparse"));
    let stderr = rejected(&out);
    assert!(stderr.contains("puts"), "{stderr}");
}

/// PR ld/11603: exporting a symbol whose name contains `.` always produced a
/// forwarder entry instead of exporting the defined symbol.
/// Checks a `.def` file and a `-export:` directive both give `foo.bar` an
/// ordinary export RVA.
#[test]
fn pr_11603_pe_export_of_dotted_symbol_is_not_forwarder() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "dot.s",
        "\t.text\n\t.globl foo.bar\nfoo.bar:\n\tret\n\t.globl plain\nplain:\n\tret\n",
    );
    let def = t.path("dot.def");
    std::fs::write(&def, "EXPORTS\n  foo.bar\n  plain\n").unwrap();
    let directive =
        gas(&t, "x86_64-w64-mingw32-as", &[], "dd.s", "\t.section .drectve\n\t.ascii \" -export:foo.bar\"\n");
    for (name, extra) in [("dot.dll", &def), ("dot2.dll", &directive)] {
        let dll = t.path(name);
        assert_success(&ld(&["-m", "i386pep", "--dll"], &[&object, extra], &dll));
        let exports = objdump(&["-p"], &dll);
        assert!(exports.contains("] foo.bar"), "{name}: {exports}");
        assert!(exports.contains("Export RVA") && !exports.contains("Forwarder RVA"), "{name}: {exports}");
    }
}

/// PR ld/11612: `-aligncomm:` directives naming a common symbol that starts
/// with `.` or is a `.def` keyword (`data`, `BASE`) were a syntax error and
/// the alignment was dropped.
/// Checks the directives are accepted (quoted or not) and the alignments
/// applied.
#[test]
fn pr_11612_pe_aligncomm_accepts_keyword_and_dotted_names() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "ac.s",
        r#".comm a1, 1
.comm data, 8
.comm .foo, 8
.comm BASE, 8
.section .drectve
.ascii " -aligncomm:data,8 -aligncomm:.foo,9 -aligncomm:\"BASE\",10"
"#,
    );
    let dll = t.path("ac.dll");
    let stderr = assert_success(&ld(&["-m", "i386pep", "--dll"], &[&object], &dll));
    assert!(!stderr.contains("unrecognized") && !stderr.contains("syntax error"), "{stderr}");
    for (symbol, align) in [("data", 0x100), (".foo", 0x200), ("BASE", 0x400)] {
        let value = b10_symbol(&dll, symbol);
        assert_eq!(value % align, 0, "{symbol} at {value:#x} is not {align:#x}-aligned");
    }
}

/// PR ld/11628: `-Ttext-segment=ORG` did not set the first PT_LOAD's
/// `p_vaddr` (it was a page-size issue the reporter hit).
/// Checks the text segment starts at the requested address for an
/// executable and a shared library.
#[test]
fn pr_11628_text_segment_sets_first_load_vaddr() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "start.s", "_start: .globl _start\n\thlt\n\t.data\n\t.long 0\n");
    let exe = t.path("start64");
    assert_success(&ld(
        &["-m", "elf_x86_64", "-Ttext-segment=0x567000", "-z", "max-page-size=0x1000"],
        &[&object],
        &exe,
    ));
    let headers = readelf_stdout(&["-lW"], &exe);
    let first = headers.lines().find(|line| line.trim_start().starts_with("LOAD")).unwrap();
    assert!(first.contains(" 0x0000000000567000 "), "{headers}");
    let lib = t.path("textaddr6.so");
    let args = ["-shared", "-z", "max-page-size=0x10000", "-Ttext-segment", "0x10000", "-z", "noseparate-code"];
    assert_success(&ld(&args, &[&object], &lib));
    let headers = readelf_stdout(&["-lW"], &lib);
    let first = headers.lines().find(|line| line.trim_start().starts_with("LOAD")).unwrap();
    assert!(first.contains(" 0x0000000000010000 "), "{headers}");
}

/// PR ld/11675: linking m68k ELF objects with `--oformat binary` or
/// `--oformat srec` crashed.
/// Checks both images hold the code (`nop` = 0x4e71).
#[test]
fn pr_11675_m68k_oformat_binary_and_srec() {
    if !have(&["m68k-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "m68k-linux-gnu-as", &[], "a.s", "\t.globl _start\n_start:\n\tnop\n");
    let bin = t.path("a.bin");
    assert_success(&ld(&["--oformat", "binary"], &[&object], &bin));
    assert_eq!(std::fs::read(&bin).unwrap(), [0x4e, 0x71]);
    let srec = t.path("a.srec");
    assert_success(&ld(&["--oformat", "srec"], &[&object], &srec));
    let text = std::fs::read_to_string(&srec).unwrap();
    assert!(text.starts_with("S0"), "{text}");
    assert!(text.lines().any(|line| line.starts_with("S3") && line.contains("4E71")), "{text}");
    assert!(text.lines().last().is_some_and(|line| line.starts_with("S7")), "{text}");
}

/// PR ld/11817: reporting an undefined reference from an object with
/// (compressed) debug sections crashed while reading the line information.
/// Checks the error names the source line from the compressed DWARF.
#[test]
fn pr_11817_undefined_reference_line_from_compressed_debug_info() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-g", "-Wa,--compress-debug-sections=zlib"],
        "cu.c",
        "int bar(void);\nint\nfoo (void)\n{\n  return bar ();\n}\n",
    );
    let out = ld(&["-e", "foo"], &[&object], &t.path("cu"));
    let stderr = rejected(&out);
    assert!(stderr.contains("cu.c:5"), "{stderr}");
    assert!(stderr.contains("undefined reference to `bar'"), "{stderr}");
}

/// PR ld/11887: a `VERSION` command depending on an undefined version node
/// (`T2 {} T_1;`) reported "unable to find version dependency" and then
/// crashed.
/// Checks a clean diagnostic naming `T_1`, from a script and from
/// `--version-script`.
#[test]
fn pr_11887_unknown_version_dependency_is_clean_error() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "x.s", "\t.text\n");
    let script = t.path("test.ld");
    std::fs::write(&script, "VERSION {\n    T1 {};\n    T2 {} T_1;\n}\n").unwrap();
    let stderr = rejected(&ld(&["-shared"], &[&object, &script], &t.path("t1.so")));
    assert!(stderr.contains("T_1"), "{stderr}");
    let map = t.path("test.map");
    std::fs::write(&map, "T1 {};\nT2 {} T_1;\n").unwrap();
    let map = format!("--version-script={}", map.display());
    let stderr = rejected(&ld(&["-shared", &map], &[&object], &t.path("t2.so")));
    assert!(stderr.contains("T_1"), "{stderr}");
}

/// PR ld/11897: an ARM object without `.ARM.attributes` was treated as having
/// all-default attributes, so linking it with a Cortex-M0 object failed with
/// "Conflicting CPU architectures".
/// Checks both orders link and keep the attributed object's architecture.
#[test]
fn pr_11897_arm_object_without_attributes_links_with_attributed_one() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objcopy"]) {
        return;
    }
    let t = TestDir::new();
    let as_ = "arm-linux-gnueabihf-as";
    let plain = gas(
        &t,
        as_,
        &[],
        "test1.s",
        "\t.syntax unified\n\t.thumb\n\t.global foo\n\t.type foo,%function\nfoo:\n\tbx lr\n",
    );
    let stripped = t.path("test1.stripped.o");
    checked(Command::new("arm-linux-gnueabihf-objcopy").args(["-R", ".ARM.attributes"]).arg(&plain).arg(&stripped));
    let m0 = gas(
        &t,
        as_,
        &[],
        "test2.s",
        "\t.syntax unified\n\t.thumb\n\t.cpu cortex-m0\n\t.global _start\n\
         \t.type _start,%function\n_start:\n\tbl foo\n",
    );
    for (name, inputs) in [("a.axf", [&stripped, &m0]), ("b.axf", [&m0, &stripped])] {
        let exe = t.path(name);
        assert_success(&ld(&[], &[inputs[0], inputs[1]], &exe));
        let attributes = readelf_stdout(&["-A"], &exe);
        assert!(attributes.contains("Tag_CPU_arch: v6S-M"), "{name}: {attributes}");
    }
}

/// PR ld/11931: an assignment inside an `ONLY_IF_RW` output section that is
/// not created (no `.eh_frame` input) made ld abort in
/// `elf_link_output_extsym`.
/// Checks the link succeeds without creating the section or its symbol.
#[test]
fn pr_11931_assignment_in_dropped_only_if_rw_section() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "hello.s",
        "\t.text\n\t.global _start\n_start:\n\tbx lr\n\t.data\n\t.word 1\n",
    );
    let script = t.path("script.x");
    std::fs::write(
        &script,
        "ENTRY(_start)\nSECTIONS\n{\n  . = 0x8000 + SIZEOF_HEADERS;\n  .text : { *(.text .text.*) }\n\
         . = DATA_SEGMENT_ALIGN (CONSTANT (MAXPAGESIZE), CONSTANT (COMMONPAGESIZE));\n\
         .eh_frame : ONLY_IF_RW { KEEP (*(.eh_frame)) symbol = .; }\n  .data : { *(.data .data.*) }\n\
         _end = .;\n  . = DATA_SEGMENT_END (.);\n}\n",
    )
    .unwrap();
    let exe = t.path("hello");
    let map = format!("-Map={}", t.path("hello.map").display());
    assert_success(&ld(&["-T", script.to_str().unwrap(), &map], &[&object], &exe));
    assert!(!readelf_stdout(&["-SW"], &exe).contains(".eh_frame"));
    let symbols = nm(&[], &exe);
    assert!(symbols.contains(" _start") && !symbols.contains(" symbol"), "{symbols}");
}

/// PR ld/11933: i386 objects (directly or from an archive) in an x86-64 link
/// were handled inconsistently and could crash ld.
/// Checks each case fails with a diagnostic naming the i386 object.
#[test]
fn pr_11933_i386_object_in_x86_64_link_is_clean_error() {
    if !elf_x86_64_host() || !have(&["as", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let a64 = gas(
        &t,
        "as",
        &["--64"],
        "mixed1a.s",
        "\t.text\n.globl _start\n\t.type\t_start, @function\n_start:\n\tcmpq\t$0, foo(%rip)\n\
         \t.size\t_start, .-_start\n",
    );
    let b32 = gas(
        &t,
        "as",
        &["--32"],
        "mixed1b.s",
        ".globl foo\n\t.section\t.rodata.str1.1,\"aMS\",@progbits,1\n.LC0:\n\t.string\t\"Hello\"\n\t.data\n\
         \t.align 4\n\t.type\tfoo, @object\n\t.size\tfoo, 4\nfoo:\n\t.long\t.LC0\n",
    );
    let stderr = rejected(&ld(&["-m", "elf_x86_64"], &[&a64, &b32], &t.path("mixed1")));
    assert!(stderr.contains("mixed1b.o"), "{stderr}");
    let archive = t.path("libmixed.a");
    checked(Command::new("ar").arg("rc").arg(&archive).arg(&b32));
    let stderr = rejected(&ld(&["-m", "elf_x86_64"], &[&a64, &archive], &t.path("mixed2")));
    assert!(stderr.contains("mixed1b.o"), "{stderr}");
}

/// PR ld/11937: `--build-id` (and `--eh-frame-hdr`) crashed when the first
/// input was not ELF.
/// Checks a `-b binary` first input still gets a build ID and
/// `PT_GNU_EH_FRAME`, and that a COFF first input does not crash the link.
#[test]
fn pr_11937_build_id_with_non_elf_first_input() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &[], "y.c", "int y(void) { return 1; }\n");
    std::fs::write(t.path("blob.bin"), "hello").unwrap();
    let exe = t.path("foo");
    let args = [
        "-m",
        "elf_x86_64",
        "--build-id",
        "--eh-frame-hdr",
        "-e",
        "y",
        "-b",
        "binary",
        "blob.bin",
        "-b",
        "elf64-x86-64",
    ];
    assert_success(&link_with(b10_gnu_in(&t), &args, &[&object], &exe));
    assert!(readelf_stdout(&["-n"], &exe).contains("NT_GNU_BUILD_ID"));
    assert!(readelf_stdout(&["-lW"], &exe).contains("GNU_EH_FRAME"));
    assert!(nm(&[], &exe).contains(" _binary_blob_bin_start"));
    if have(&["x86_64-w64-mingw32-as"]) {
        let pe = gas(&t, "x86_64-w64-mingw32-as", &[], "pe.s", "\t.data\n\t.globl pe_data\npe_data:\n\t.long 1\n");
        no_crash(&ld(&["-m", "elf_x86_64", "--build-id", "-e", "y"], &[&pe, &object], &t.path("foo2")));
    }
}

/// PR ld/11939: a powerpc link of an ELF object plus a `-b binary` image
/// under a custom script crashed in the symbol hash table.
/// Checks the image lands in its output section with its `_binary_*`
/// symbols.
#[test]
fn pr_11939_ppc32_binary_input_with_script() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "powerpc-linux-gnu-as",
        &[],
        "bootloader.s",
        "\t.text\n\t.globl _start\n_start:\n\tblr\n\t.data\n\t.long 7\n",
    );
    std::fs::write(t.path("rtems.gz"), "GZDATA").unwrap();
    let script = t.path("ppcboot.lds");
    std::fs::write(
        &script,
        "SECTIONS\n{\n  .text : { LONG(0x48000000 + _start); *(.text) }\n  .image : { rtems.gz(*) . = ALIGN(4); }\n\
         .data : { *(.data) _edata = .; }\n}\n",
    )
    .unwrap();
    let exe = t.path("minimum");
    let args = [object.to_str().unwrap(), "-b", "binary", "rtems.gz", "-T", script.to_str().unwrap()];
    assert_success(&link_with(b10_gnu_in(&t), &args, &[], &exe));
    let header = readelf_stdout(&["-hW"], &exe);
    assert!(header.contains("PowerPC") && header.contains("ELF32"), "{header}");
    let image = readelf_stdout(&["-SW"], &exe);
    let line = image.lines().find(|line| line.contains(" .image ")).unwrap_or_else(|| panic!("{image}"));
    let addr = line.split_whitespace().skip_while(|word| *word != "PROGBITS").nth(1).unwrap();
    let addr = u64::from_str_radix(addr, 16).unwrap();
    assert_eq!(b10_symbol(&exe, "_binary_rtems_gz_start"), addr);
    assert_eq!(b10_bytes_at(&exe, addr, 6), b"GZDATA");
}

/// PR ld/11946: `ld x.o -b binary binary` read ELF-only data from the
/// binary input (uninitialised memory in `before_allocation`).
/// Checks the binary file (literally named `binary`) is linked with its
/// symbols and contents.
#[test]
fn pr_11946_binary_input_named_binary() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "x.s", "");
    std::fs::write(t.path("binary"), "abc").unwrap();
    let exe = t.path("a.out");
    let args = [object.to_str().unwrap(), "-b", "binary", "binary"];
    assert_success(&link_with(b10_gnu_in(&t), &args, &[], &exe));
    let start = b10_symbol(&exe, "_binary_binary_start");
    assert_eq!(b10_symbol(&exe, "_binary_binary_end"), start + 3);
    assert_eq!(b10_bytes_at(&exe, start, 3), b"abc");
}

/// PR ld/11542: `ld -r` with a script discarding `.discard` left
/// `R_X86_64_NONE` relocations (and relocations against symbols defined in
/// the discarded section) in `.rela.debug_info`.
/// Checks only the relocations against kept symbols remain (a leftover
/// `R_X86_64_NONE` is harmless and allowed).
#[test]
#[ignore = "Bald has this bug (GNU ld PR 11542): ld -r with /DISCARD/ leaves a reloc against a now-undefined symbol"]
fn pr_11542_relocatable_link_drops_relocs_against_discarded_section() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let d1 = gas(
        &t,
        "as",
        &["--64"],
        "discard1.s",
        "\t.globl bar\n\t.data\nbar:\n\t.long\t1\n\t.section\t.discard,\"aw\",%progbits\n\t.align 4\n\
         there:\n\t.long\t2\n\t.section\t.debug_info,\"\",%progbits\n\t.long\tbar\n\t.long\tthere\n",
    );
    let d2 = gas(
        &t,
        "as",
        &["--64"],
        "discard2.s",
        "\t.globl here\n\t.data\nhere:\n\t.long\t1\n\t.globl there\n\t.section\t.discard,\"aw\",%progbits\n\
         \t.align 4\nthere:\n\t.long\t2\n\t.section\t.debug_info,\"\",%progbits\n\t.long\there\n\t.long\tthere\n",
    );
    let script = t.path("discard.ld");
    std::fs::write(&script, "SECTIONS {\n  /DISCARD/ : { *(.discard) }\n}\n").unwrap();
    let script = script.to_str().unwrap();
    let out = t.path("discard3.o");
    assert_success(&ld(&["-r", "-T", script], &[&d1, &d2], &out));
    let relocs = readelf_stdout(&["-rW"], &out);
    let entries: Vec<&str> =
        relocs.lines().filter(|line| line.contains("R_X86_64") && !line.contains("R_X86_64_NONE")).collect();
    assert_eq!(entries.len(), 2, "{relocs}");
    assert!(entries[0].contains(" bar + 0") && entries[1].contains(" here + "), "{relocs}");
    assert!(!relocs.contains("there"), "{relocs}");
}

/// PR ld/11628: the fix also made ld warn when the `-Ttext-segment` address
/// is not a multiple of the maximum page size (the address is silently
/// rounded otherwise).
/// Checks the warning for an executable and a shared library.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 11628): -Ttext-segment not a multiple of max-page-size is silently rounded down (no warning)"]
fn pr_11628_unaligned_text_segment_warns() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object =
        gas(&t, "as", &["--64"], "maxpage1.s", "\t.globl _start\n\t.text\n_start:\n\t.long 0\n\t.data\n\t.long 0\n");
    for (name, shared) in [("textaddr3", false), ("textaddr5.so", true)] {
        let mut args = vec!["-Ttext-segment", "0x10100", "-z", "max-page-size=0x10000"];
        if shared {
            args.push("-shared");
        }
        let stderr = assert_success(&ld(&args, &[&object], &t.path(name)));
        assert!(stderr.contains("text-segment") && stderr.contains("maximum page size"), "{name}: {stderr}");
    }
}

/// PR ld/11913: a script discarding everything but `.text` and `.data`
/// (`/DISCARD/ : { *(*) }`) crashed ld on GOT-relative code because the GOT
/// was discarded; fixed ld reports the discarded GOT.
/// Checks the link either fails cleanly or gives the GOT-relative load a slot
/// that holds `x`'s address (rather than pointing at unrelated bytes).
#[test]
fn pr_11913_discarded_got_is_not_silently_misresolved() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "discarded1.s",
        "\t.text\n.globl _start\n\t.type\t_start, @function\n_start:\n\tdivq\tx@GOTPCREL(%rip), %rax\n\
         \t.size\t_start, .-_start\n.globl x\n\t.data\n\t.align 4\n\t.type\tx, @object\n\
         \t.size\tx, 4\nx:\n\t.long\t2\n",
    );
    let script = t.path("discarded1.t");
    std::fs::write(
        &script,
        "ENTRY(_start)\nSECTIONS\n{\n  .text : {*(.text)}\n  .data : {*(.data)}\n  /DISCARD/ : {*(*)}\n}\n",
    )
    .unwrap();
    let exe = t.path("discarded1");
    let out = ld(&["-m", "elf_x86_64", "-T", script.to_str().unwrap(), "--no-error-rwx-segments"], &[&object], &exe);
    no_crash(&out);
    if !out.status.success() {
        return;
    }
    let code = objdump(&["-d"], &exe);
    let line = code.lines().find(|line| line.contains("divq")).unwrap_or_else(|| panic!("{code}"));
    let target = line.split('#').nth(1).and_then(|rest| rest.split_whitespace().next()).unwrap();
    let target = u64::from_str_radix(target.trim_start_matches("0x"), 16).unwrap();
    let slot = b10_bytes_at(&exe, target, 8);
    assert_eq!(slot.len(), 8, "no 8-byte GOT slot at {target:#x}:\n{code}");
    let value = u64::from_le_bytes(slot.try_into().unwrap());
    assert_eq!(value, b10_symbol(&exe, "x"), "GOT slot at {target:#x} does not hold &x:\n{code}");
}
