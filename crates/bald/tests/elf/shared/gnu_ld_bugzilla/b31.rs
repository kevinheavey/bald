//! Batch b31: GNU ld PRs 26048-26626.

use super::*;

/// Link `inputs` with `gcc <flags>` through the GNU personality into `name`
/// in the temp dir; the link must succeed.
fn b31_gcc_link(t: &TestDir, flags: &[&str], inputs: &[&PathBuf], name: &str) -> PathBuf {
    let exe = t.path(name);
    let out = driver(t, "gcc").args(flags).args(inputs).arg("-o").arg(&exe).output().unwrap();
    assert_success(&out);
    exe
}

/// `(name, vma, size)` of every section in `objdump -h` output.
fn b31_sections(headers: &str) -> Vec<(String, u64, u64)> {
    headers
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() < 7 || fields[0].parse::<u32>().is_err() {
                return None;
            }
            let size = u64::from_str_radix(fields[2], 16).ok()?;
            let vma = u64::from_str_radix(fields[3], 16).ok()?;
            Some((fields[1].to_owned(), vma, size))
        })
        .collect()
}

/// A hex field (`ImageBase`, `SizeOfImage`, ...) of `objdump -p` output.
fn b31_pe_field(headers: &str, field: &str) -> u64 {
    let line = headers.lines().find(|line| line.split_whitespace().next() == Some(field)).expect(field);
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
}

/// The address `nm` gives `symbol` in `image`.
fn b31_symbol(image: &Path, symbol: &str) -> u64 {
    let symbols = nm(&[], image);
    let line = symbols.lines().find(|line| line.split_whitespace().nth(2) == Some(symbol)).expect(symbol);
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// PR ld/26048: a MinGW `-gsplit-dwarf` object's `.debug_*.dwo` sections
/// (long COFF names `/4`, `/24`, ...) were placed at a VMA below the image
/// base, giving an image Windows refused to load ("section below image
/// base"; GNU ld 2.41 still does this for such input).
/// Checks every section of the image lies inside [ImageBase, ImageBase +
/// SizeOfImage).
#[test]
fn pr_26048_pe_split_dwarf_sections_stay_inside_the_image() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "s.s",
        "\t.text\n\t.globl start\nstart:\n\txorl %eax, %eax\n\tret\n\
         \t.section .debug_info.dwo,\"e\"\n\t.long 1,2,3,4\n\
         \t.section .debug_abbrev.dwo,\"e\"\n\t.byte 1,2,3\n\
         \t.section .debug_str.dwo,\"e\"\n\t.asciz \"hello\"\n\
         \t.section .debug_info,\"dr\"\n\t.long 5,6\n",
    );
    let exe = t.path("s.exe");
    let stderr = assert_success(&ld(&["-m", "i386pep", "-e", "start"], &[&object], &exe));
    assert!(!stderr.contains("below image base"), "{stderr}");
    let headers = objdump(&["-h", "-p"], &exe);
    let base = b31_pe_field(&headers, "ImageBase");
    let end = base + b31_pe_field(&headers, "SizeOfImage");
    let sections = b31_sections(&headers);
    assert!(!sections.is_empty(), "{headers}");
    for (name, vma, size) in &sections {
        assert!(*vma >= base && vma + size <= end, "{name} at {vma:#x}+{size:#x} outside {base:#x}..{end:#x}");
    }
}

/// PR ld/26150: fat LTO objects archived with a plain `ar` index list a
/// symbol (from a top-level asm statement) that the IR does not define;
/// with --start-group ld loaded the member again and hit an assertion.
/// Checks the link fails with an ordinary undefined-symbol diagnostic.
#[test]
fn pr_26150_lto_archive_index_naming_asm_symbol_fails_cleanly() {
    if !elf_x86_64_host() || !have(&["gcc", "llvm-ar"]) {
        return;
    }
    let t = TestDir::new();
    let fat = ["-O2", "-flto", "-ffat-lto-objects"];
    let o0 = cc(&t, "gcc", &fat, "o0.c", "int archive0__object0(void) { return 42; }\n");
    let o1 = cc(
        &t,
        "gcc",
        &fat,
        "o1.c",
        "__asm__(\".text\\n.globl archive0__object1\\n.type archive0__object1,@function\\n\
         archive0__object1:\\n jmp archive0__object0\\n\");\n",
    );
    let o2 = cc(
        &t,
        "gcc",
        &fat,
        "o2.c",
        "int archive0__object0(void);\nint archive0__object2(void) { return archive0__object0(); }\n",
    );
    let main = cc(
        &t,
        "gcc",
        &fat,
        "main.c",
        "int archive0__object1(void);\nint archive0__object2(void);\n\
         int main(void) { return archive0__object1() + archive0__object2(); }\n",
    );
    let archive = t.path("lib.a");
    checked(Command::new("llvm-ar").arg("rcs").arg(&archive).args([&o1, &o2, &o0]));
    let index = nm(&["-s"], &archive);
    assert!(index.contains("archive0__object1 in o1.o"), "{index}");
    for group in [true, false] {
        let mut command = driver(&t, "gcc");
        command.args(["-O2", "-flto"]).arg(&main);
        if group {
            command.arg("-Wl,--start-group").arg(&archive).arg("-Wl,--end-group");
        } else {
            command.arg(&archive);
        }
        let out = command.arg("-o").arg(t.path("x")).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(!out.status.success(), "group {group}: {stderr}");
        assert!(!stderr.contains("panicked"), "group {group}: {stderr}");
        assert!(stderr.contains("archive0__object"), "group {group}: {stderr}");
    }
}

/// PR ld/26163: `--defsym g=real_g` with `real_g` defined only in an LTO
/// object let LTO drop `real_g`, so the non-LTO caller of `g` jumped to 0.
/// Checks the upstream pr26163 program runs and prints PASS.
#[test]
fn pr_26163_lto_defsym_alias_of_ir_definition() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let a = cc(
        &t,
        "gcc",
        &["-O2", "-fno-lto"],
        "a.c",
        "extern int counter;\nextern void g(void);\nvoid f(void)\n{\n  g();\n  counter++;\n}\n",
    );
    let b = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "b.c",
        "#include <stdio.h>\nint counter;\nextern void f(void);\nvoid real_g(void) { counter++; }\n\
         int main()\n{\n  real_g();\n  f();\n  if (counter == 3)\n    printf(\"PASS\\n\");\n  return 0;\n}\n",
    );
    for (name, inputs) in [("ab", [&a, &b]), ("ba", [&b, &a])] {
        let exe = b31_gcc_link(&t, &["-O2", "-flto", "-Wl,--defsym,g=real_g"], &inputs, name);
        let result = run(&exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{name}: {result:?}");
    }
}

const B31_PR26262A: &str = "#include <stdio.h>\nint counter;\nextern void foo(void);\nextern void xxx(void);\n\
    void bar(void) {}\nint main(void)\n{\n  bar();\n  foo();\n  xxx();\n  if (counter == 1)\n    \
    printf(\"PASS\\n\");\n  return 0;\n}\n";

/// PR ld/26262: a weak definition in a later non-LTO object replaced the
/// prevailing strong definition of `bar` in an LTO object, so `xxx` called
/// the weak `bar` (which aborts).
/// Checks the upstream pr26262a/b programs print PASS in both input orders.
#[test]
fn pr_26262_weak_definition_does_not_replace_ir_definition() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let a = cc(&t, "gcc", &["-O2", "-flto"], "a.c", B31_PR26262A);
    let b = cc(
        &t,
        "gcc",
        &["-O2"],
        "b.c",
        "#include <stdlib.h>\nextern int counter;\nvoid foo(void) { counter++; }\n\
         __attribute__((weak)) void bar(void) { abort(); }\n",
    );
    let c = cc(&t, "gcc", &["-O2"], "c.c", "extern void bar(void);\nvoid xxx(void) { bar(); }\n");
    for (name, inputs) in [("a", [&a, &b, &c]), ("b", [&b, &c, &a])] {
        let exe = b31_gcc_link(&t, &["-O2", "-flto"], &inputs, name);
        let result = run(&exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{name}: {result:?}");
    }
}

/// PR ld/26265: `-r --gc-sections` with only `-init` (or `-fini`) naming a
/// root failed with "gc-sections requires either an entry or an undefined
/// symbol".
/// Checks both links succeed, keep the named function and collect the rest.
#[test]
fn pr_26265_relocatable_gc_sections_rooted_by_init_or_fini() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "a.s",
        ".section .text.myinit,\"ax\",@progbits\n.globl myinit\nmyinit: ret\n\
         .section .text.myfini,\"ax\",@progbits\n.globl myfini\nmyfini: ret\n\
         .section .text.dead,\"ax\",@progbits\n.globl dead\ndead: ret\n",
    );
    for (option, symbol, section) in [("-init", "myinit", ".text.myinit"), ("-fini", "myfini", ".text.myfini")] {
        let out = t.path(&format!("r{option}.o"));
        let stderr = assert_success(&ld(&["-r", "--gc-sections", option, symbol], &[&object], &out));
        assert!(!stderr.contains("gc-sections requires"), "{stderr}");
        let sections = readelf_stdout(&["-SW"], &out);
        assert!(sections.contains(section), "{option}: {sections}");
        assert!(!sections.contains(".text.dead"), "{option}: {sections}");
    }
}

/// PR ld/26267: a strong definition of `bar` in a non-LTO object alongside
/// the one in an LTO object was not reported, and the wrong `bar` ran.
/// Checks the upstream pr26267 link fails with a multiple definition error
/// in both input orders.
#[test]
fn pr_26267_lto_multiple_definition_is_reported() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let a = cc(&t, "gcc", &["-O2", "-flto", "-fno-fat-lto-objects"], "a.c", B31_PR26262A);
    let b = cc(
        &t,
        "gcc",
        &["-O2"],
        "b.c",
        "#include <stdlib.h>\nextern int counter;\nvoid foo(void) { counter++; }\nvoid bar(void) { abort(); }\n",
    );
    let c = cc(&t, "gcc", &["-O2"], "c.c", "extern void bar(void);\nvoid xxx(void) { bar(); }\n");
    for (name, inputs) in [("a", [&a, &b, &c]), ("b", [&b, &c, &a])] {
        let out = driver(&t, "gcc").arg("-flto").args(inputs).arg("-o").arg(t.path(name)).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(!out.status.success(), "{name}: {stderr}");
        assert!(!stderr.contains("panicked"), "{name}: {stderr}");
        assert!(stderr.contains("bar"), "{name}: {stderr}");
        assert!(stderr.contains("duplicate symbol") || stderr.contains("multiple definition"), "{name}: {stderr}");
    }
}

/// PR ld/26312: an AArch64 BTI PLT (24-byte entries after a 32-byte PLT0)
/// kept `sh_entsize` 24 although `sh_size` was not a multiple of it, so
/// tools treated `.plt` as corrupt.
/// Checks `.plt` `sh_entsize` is 0 or divides its size (with and without
/// PAC-PLT), and the BTI program calls through its PLT under qemu.
#[test]
fn pr_26312_aarch64_bti_plt_entsize_matches_size() {
    if !have(&["aarch64-linux-gnu-as", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let main = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "x.s",
        "\t.text\n\t.global _start\n\t.type _start, %function\n_start:\n\thint 34\n\tbl f1\n\tmov x19, x0\n\
         \tbl f2\n\tadd x19, x19, x0\n\tbl f3\n\tadd x0, x19, x0\n\tmov x8, #93\n\tsvc #0\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let mut library = String::from("\t.text\n");
    for i in 1..=3 {
        let value = i * 10;
        library.push_str(&format!(
            "\t.global f{i}\n\t.type f{i}, %function\nf{i}:\n\thint 34\n\tmov w0, #{value}\n\tret\n"
        ));
    }
    library.push_str("\t.section .note.GNU-stack,\"\",@progbits\n");
    let lib_object = gas(&t, "aarch64-linux-gnu-as", &[], "l.s", &library);
    let lib = t.path("libl.so");
    assert_success(&ld(&["-m", "aarch64linux", "-shared"], &[&lib_object], &lib));
    let rpath = t.dir.path().to_str().unwrap();
    for pac in [false, true] {
        let exe = t.path(if pac { "x-pac" } else { "x" });
        let mut args = vec!["-m", "aarch64linux", "-z", "force-bti", "-dynamic-linker", "/lib/ld-linux-aarch64.so.1"];
        args.extend(["-rpath", rpath]);
        if pac {
            args.extend(["-z", "pac-plt"]);
        }
        assert_success(&ld(&args, &[&main, &lib], &exe));
        let dynamic = readelf_stdout(&["-d"], &exe);
        assert!(dynamic.contains("AARCH64_BTI_PLT"), "{dynamic}");
        let sections = readelf_stdout(&["-SW"], &exe);
        let plt = sections.lines().find(|line| line.contains(" .plt ")).expect(".plt");
        let fields: Vec<&str> = plt.split(']').nth(1).unwrap().split_whitespace().collect();
        let size = u64::from_str_radix(fields[4], 16).unwrap();
        let entsize = u64::from_str_radix(fields[5], 16).unwrap();
        assert!(entsize == 0 || size.is_multiple_of(entsize), "pac {pac}: {plt}");
        if !pac {
            // glibc's ld.so does not sign PLTGOT entries, so only BTI runs.
            let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
            assert_eq!(result.status.code(), Some(60), "{result:?}");
        }
    }
}

/// PR ld/26314: with LTO objects, an --as-needed shared library defining a
/// function and the variable it shares was not found needed before a later
/// archive's copy was extracted, so the program ended up with two copies of
/// the variable.
/// Checks the program sees the library's write (one copy) and needs the
/// library, with a plain and an LTO archive member.
#[test]
fn pr_26314_lto_as_needed_library_shares_its_variable() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let lib_object = cc(
        &t,
        "gcc",
        &["-O2", "-fPIC"],
        "lib.c",
        "int cleanup_count;\nvoid lib_cleanup(void) { cleanup_count = 7; }\n\
         int read_count(void) { return cleanup_count; }\n",
    );
    let lib = b31_gcc_link(&t, &["-shared"], &[&lib_object], "liblib.so");
    let main = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "main.c",
        "#include <stdio.h>\nvoid lib_cleanup(void);\nint read_count(void);\n\
         int main(void) { lib_cleanup(); printf(\"%d\\n\", read_count()); return 0; }\n",
    );
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    for (name, flags) in [("plain", &["-O2"][..]), ("lto", &["-O2", "-flto"][..])] {
        let member = cc(
            &t,
            "gcc",
            flags,
            &format!("arc-{name}.c"),
            "int cleanup_count;\nint read_count(void) { return cleanup_count + 100; }\n",
        );
        let archive = t.path(&format!("libarc-{name}.a"));
        checked(Command::new("ar").arg("rc").arg(&archive).arg(&member));
        let args = ["-O2", "-flto", "-Wl,--as-needed", rpath.as_str()];
        let exe = b31_gcc_link(&t, &args, &[&main, &lib, &archive], &format!("x-{name}"));
        let result = run(&exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "7\n", "{name}: {result:?}");
        assert!(readelf_stdout(&["-d"], &exe).contains("liblib.so]"), "{name}");
    }
}

/// PR ld/26378: output sections fed only by linker-script data statements
/// (`BYTE`, `LONG`) were always made writable, so `(NOLOAD)` `.plt` and
/// `.text.foo` came out `WAX` and a script-only `ROM` section `WA`.
/// Checks those sections carry no SHF_WRITE and the NOLOAD ones are NOBITS.
#[test]
fn pr_26378_script_data_sections_are_not_writable() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = ".section .text.foo,\"ax\",@progbits\n.global foo\n.type foo,%function\nfoo:\n ret\n";
    let object = gas(&t, "as", &[], "a.s", source);
    write(&t, "a.ld", "SECTIONS {\n .plt (NOLOAD) : { BYTE(0) }\n .text.foo (NOLOAD) : { BYTE(0) }\n}\n");
    write(&t, "b.ld", "SECTIONS {\n .text : { *(.text*) }\n .rodata : { BYTE(1) }\n ROM : { LONG(5) }\n}\n");
    let noload = t.path("a.out");
    assert_success(&ld(&["-T", t.path("a.ld").to_str().unwrap()], &[&object], &noload));
    let rom = t.path("b.out");
    assert_success(&ld(&["-T", t.path("b.ld").to_str().unwrap()], &[&object], &rom));
    let headers = |image: &Path| -> Vec<(String, String, String)> {
        readelf_stdout(&["-SW"], image)
            .lines()
            .filter_map(|line| {
                let rest = line.trim_start().strip_prefix('[')?.split_once(']')?.1;
                let fields: Vec<&str> = rest.split_whitespace().collect();
                if fields.len() < 10 {
                    return None;
                }
                Some((fields[0].to_owned(), fields[1].to_owned(), fields[6].to_owned()))
            })
            .collect()
    };
    let noload_headers = headers(&noload);
    let nobits: Vec<_> = noload_headers.iter().filter(|(_, kind, _)| kind == "NOBITS").collect();
    assert_eq!(nobits.len(), 2, "{noload_headers:?}");
    for (name, _, flags) in nobits {
        assert!(flags.contains('A') && !flags.contains('W'), "{name} flags {flags}");
    }
    let rom_headers = headers(&rom);
    for wanted in [".rodata", "ROM"] {
        let (_, kind, flags) = rom_headers.iter().find(|(name, _, _)| name == wanted).expect(wanted);
        assert_eq!(kind, "PROGBITS", "{wanted}");
        assert_eq!(flags, "A", "{wanted}");
    }
}

/// PR ld/26530: with an LTO main object, `--as-needed lib.so lib.a` took
/// the symbol from the archive member (which aborts) instead of the shared
/// library listed first.
/// Checks the program uses the library's definition and needs it, with a
/// plain and an LTO archive member.
#[test]
fn pr_26530_lto_as_needed_library_before_archive_wins() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let lib_object = cc(&t, "gcc", &["-O2", "-fPIC"], "a.c", "int lib_value(void) { return 1; }\n");
    let lib = b31_gcc_link(&t, &["-shared"], &[&lib_object], "libpr.so");
    let main = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "c.c",
        "#include <stdio.h>\nint lib_value(void);\n\
         int main(void) { if (lib_value() == 1) printf(\"PASS\\n\"); return 0; }\n",
    );
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    for (name, flags) in [("plain", &["-O2"][..]), ("lto", &["-O2", "-flto"][..])] {
        let source = "#include <stdlib.h>\nint lib_value(void) { abort(); }\n";
        let member = cc(&t, "gcc", flags, &format!("b-{name}.c"), source);
        let archive = t.path(&format!("libpr-{name}.a"));
        checked(Command::new("ar").arg("rc").arg(&archive).arg(&member));
        let exe = b31_gcc_link(&t, &["-O2", "-flto", "-Wl,--as-needed", &rpath], &[&main, &lib, &archive], name);
        let result = run(&exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{name}: {result:?}");
        assert!(readelf_stdout(&["-d"], &exe).contains("libpr.so]"), "{name}");
    }
}

/// PR ld/26554: `--out-implib` for a MinGW executable that exports nothing
/// crashed ld (NULL DLL name in pe_dll_generate_implib).
/// Checks such links succeed, with and without --enable-reloc-section.
#[test]
fn pr_26554_pe_exe_out_implib_without_exports() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "x86_64-w64-mingw32-gcc", &[], "m.c", "int start(void) { return 0; }\n");
    for (name, extra) in [("plain", &[][..]), ("reloc", &["--enable-reloc-section"][..])] {
        let implib = t.path(&format!("{name}.dll.a"));
        let mut args = vec!["-m", "i386pep", "-e", "start", "--out-implib", implib.to_str().unwrap()];
        args.extend(extra);
        let out = ld(&args, &[&object], &t.path(&format!("{name}.exe")));
        no_crash(&out);
        assert_success(&out);
    }
}

/// PR ld/26569: an R_RISCV_RVC_JUMP on the last two bytes of a section was
/// applied as a 32-bit field, reading and writing past the section.
/// Checks a program whose `.text` ends in a relocated `c.j` runs correctly,
/// with and without relaxation.
#[test]
fn pr_26569_riscv_rvc_jump_at_end_of_section() {
    if !have(&["riscv64-linux-gnu-as", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv64gc"],
        "a.s",
        "\t.option rvc\n\t.text\n\t.globl _start\n_start:\n\tli a0, 0\n\tj tail\ntarget:\n\taddi a0, a0, 40\n\
         \tli a7, 93\n\tecall\ntail:\n\tc.addi a0, 2\n\tc.j target\n",
    );
    let relocs = readelf_stdout(&["-rW"], &object);
    assert!(relocs.contains("R_RISCV_RVC_JUMP"), "{relocs}");
    for relax in ["--relax", "--no-relax"] {
        let exe = t.path(&format!("a{relax}"));
        assert_success(&ld(&["-m", "elf64lriscv", "-static", relax], &[&object], &exe));
        let result = Command::new("qemu-riscv64-static").arg(&exe).output().unwrap();
        assert_eq!(result.status.code(), Some(42), "{relax}: {result:?}");
    }
}

/// PR ld/26583: a REL32 (`lea var(%rip)`) against a COFF common symbol
/// resolved to the wrong address, off by the common's size.
/// Checks each `lea` in the PE image targets its common symbol's address.
#[test]
fn pr_26583_pe_rel32_to_common_symbol() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "x.s",
        "\t.text\n\t.align 16\n\t.globl getaddr1\n\t.def getaddr1; .scl 2; .type 32; .endef\ngetaddr1:\n\
         \tleaq var(%rip), %rax\n\tret\n\t.globl getaddr2\ngetaddr2:\n\tleaq var2(%rip), %rax\n\tret\n\
         \t.comm var, 1\n\t.comm var2, 8\n\t.globl begin\nbegin:\n\tret\n",
    );
    let exe = t.path("x.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "begin"], &[&object], &exe));
    let disassembly = objdump(&["-dw"], &exe);
    for (function, symbol) in [("getaddr1", "var"), ("getaddr2", "var2")] {
        let header = format!("<{function}>:");
        let body = &disassembly[disassembly.find(&header).expect(function)..];
        let lea = body.lines().find(|line| line.contains("lea")).unwrap();
        let target = lea.split("# ").nth(1).unwrap().split_whitespace().next().unwrap();
        let target = u64::from_str_radix(target, 16).unwrap();
        assert_eq!(target, b31_symbol(&exe, symbol), "{function}: {lea}");
    }
}

/// PR ld/26588: --out-implib for an output with no exports crashed when
/// --enable-reloc-section was in effect; the first fix then stopped
/// writing the (empty) import library DLLs with no exports relied on.
/// Checks a DLL with no exports still gets an import library naming it,
/// with and without --enable-reloc-section.
#[test]
fn pr_26588_pe_dll_without_exports_gets_import_library() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "x86_64-w64-mingw32-gcc", &[], "d.c", "int helper(void) { return 1; }\n");
    for (name, extra) in [("plain", &[][..]), ("reloc", &["--enable-reloc-section"][..])] {
        let implib = t.path(&format!("lib{name}.dll.a"));
        let mut args = vec!["-m", "i386pep", "--dll", "-e", "0", "--exclude-all-symbols", "--out-implib"];
        args.push(implib.to_str().unwrap());
        args.extend(extra);
        assert_success(&ld(&args, &[&object], &t.path(&format!("{name}.dll"))));
        let symbols = nm(&[], &implib);
        assert!(symbols.contains(&format!("_head_{name}_dll")), "{name}: {symbols}");
        assert!(symbols.contains(&format!("{name}_dll_iname")), "{name}: {symbols}");
    }
}
