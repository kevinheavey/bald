//! Shared libraries and dynamically linked programs.

use super::*;

/// Gold PR 11264: gold left SHF_LINK_ORDER off `.ARM.exidx` (and its
/// sh_link unset) in shared libraries, so GNU tools warned "sh_link not set
/// for section `.ARM.exidx'". The section must have SHF_LINK_ORDER and link
/// to the text section it indexes.
#[test]
fn pr_11264_arm_exidx_has_link_order_in_shared_library() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-as"]) else { return };
    f.gas(
        "arm-linux-gnueabihf-as",
        "exidx",
        r#"
	.syntax unified
	.text
	.globl f
	.type f,%function
f:
	.fnstart
	push {r4, lr}
	.save {r4, lr}
	bl g
	pop {r4, pc}
	.fnend
	.globl g
	.type g,%function
g:
	.fnstart
	bx lr
	.cantunwind
	.fnend
"#,
        &[],
    );
    f.gold_ok(&["-shared", "exidx.o", "-o", "libexidx.so"]);
    let headers = f.readelf(&["-S"], "libexidx.so");
    let row = |name: &str| -> Vec<String> {
        let line = headers.lines().find(|line| line.split_whitespace().any(|w| w == name)).unwrap();
        let (index, rest) = line.split_once(']').unwrap();
        let mut fields: Vec<String> = rest.split_whitespace().map(str::to_string).collect();
        fields.insert(0, index.trim_start().trim_start_matches('[').trim().to_string());
        fields
    };
    let exidx = row(".ARM.exidx");
    let text = row(".text");
    // [index, name, type, addr, off, size, es, flags, link, info, align]
    assert!(exidx[7].contains('L'), "no SHF_LINK_ORDER on .ARM.exidx: {exidx:?}");
    assert_eq!(exidx[8], text[0], ".ARM.exidx sh_link is not .text:\n{headers}");
}

/// Gold PR 11533: a shared library whose data needed 16 KiB alignment, linked
/// with `-z max-page-size=0x1000`, had a PT_LOAD whose offset and address
/// disagreed modulo its alignment ("ELF load command address/offset not
/// properly aligned"). The library must load and `foo` must be aligned.
#[test]
fn pr_11533_overaligned_data_in_shared_library_loads() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "foo.c", "int foo __attribute__ ((aligned(16384))) = 128;\n", &["-fPIC"]);
    f.gold_ok(&["-z", "max-page-size=0x1000", "-shared", "-o", "libgold.so", "foo.o"]);
    for load in f.segments("libgold.so", "LOAD") {
        assert_eq!(load.offset % load.align, load.vaddr % load.align, "misaligned PT_LOAD {load:?}");
    }
    f.write(
        "main.c",
        "#include <stdio.h>\nextern int foo;\nint main(void)\n{\n  \
         printf(\"%d %d\\n\", foo, (int)((unsigned long)&foo % 16384));\n  return 0;\n}\n",
    );
    f.run_ok("gcc", &["main.c", "libgold.so", "-Wl,-rpath,.", "-o", "main"]);
    let out = f.exec("main");
    assert_eq!(stdout(&out), "128 0\n", "{}", stderr(&out));
}

/// Gold PR 11712: wine links with `--section-start .interp=0x7bf00400`; gold
/// left the ELF and program headers in a segment at the default base, and
/// ld.so crashed. The fix (and GNU ld) moves the headers' segment next to
/// the placed `.interp`, so the headers are loaded just below it and the
/// file stays small.
#[test]
#[ignore = "Bald follows LLD here (gold PR 11712): headers stay at the default base, leaving a ~2 GB gap before .interp"]
fn pr_11712_section_start_interp_moves_headers_with_it() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "main.c", "#include <stdio.h>\nint main(void) { puts(\"hello\"); return 0; }\n", &[]);
    f.driver_link_ok(
        "gcc",
        &["-no-pie", "main.o", "-Wl,--export-dynamic", "-Wl,--section-start,.interp=0x7bf00400", "-o", "wine"],
    );
    assert_eq!(stdout(&f.exec("wine")), "hello\n");
    let (interp, _, _) = f.section("wine", ".interp").unwrap();
    assert_eq!(interp, 0x7bf0_0400);
    let phdr = f.segments("wine", "PHDR");
    assert!(
        phdr.first().is_some_and(|p| (0x7bf0_0000..0x7bf0_0400).contains(&p.vaddr)),
        "program headers not placed below .interp: {phdr:?}"
    );
    let size = std::fs::metadata(f.path("wine")).unwrap().len();
    assert!(size < 1 << 20, "output is {size} bytes");
}

/// Gold PR 11805 (and its duplicate 11483): in executables gold put
/// `.rela.plt` before `.rela.dyn`, so prelink failed with "DT_JMPREL tag not
/// adjacent to DT_RELA relocations". The PLT relocations must directly
/// follow the other dynamic relocations, in x86-64 and i386 programs.
#[test]
fn pr_11805_jmprel_directly_follows_dynamic_relocs() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let source = "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n";
    let mut variants = vec![(vec!["-no-pie"], "RELA"), (vec!["-pie", "-fPIE"], "RELA")];
    if f.have_m32() {
        variants.push((vec!["-m32", "-no-pie"], "REL"));
    }
    for (flags, kind) in variants {
        f.write("m.c", source);
        let mut args: Vec<&str> = flags.clone();
        args.extend(["m.c", "-o", "m"]);
        f.driver_link_ok("gcc", &args);
        let dynamic = f.readelf(&["-d"], "m");
        let tag = |name: &str| -> u64 {
            let line = dynamic
                .lines()
                .find(|line| line.contains(&format!("({name})")))
                .unwrap_or_else(|| panic!("no {name} in {flags:?}:\n{dynamic}"));
            let value = line.split(')').nth(1).unwrap().split_whitespace().next().unwrap();
            value.strip_prefix("0x").map_or_else(|| value.parse().unwrap(), |hex| u64::from_str_radix(hex, 16).unwrap())
        };
        let (start, size) = (tag(kind), tag(&format!("{kind}SZ")));
        assert_eq!(start + size, tag("JMPREL"), "{flags:?}: DT_JMPREL not adjacent to DT_{kind}:\n{dynamic}");
        assert_eq!(stdout(&f.exec("m")), "hi\n");
    }
}

/// Gold PR 11866: a `-z relro` shared library stopped loading after
/// `strip --strip-unneeded` ("ELF load command address/offset not properly
/// aligned"), because gold's PT_GNU_RELRO did not end on a page boundary
/// and its RW PT_LOAD mapped unused file bytes. The stripped library must
/// still work.
#[test]
fn pr_11866_relro_library_still_loads_after_strip() {
    let Some(f) = Fixture::native(&["gcc", "strip"]) else { return };
    f.cc(
        "gcc",
        "l.c",
        "#include <stdio.h>\nstatic const char *const names[] = { \"alpha\", \"beta\", \"gamma\" };\n\
         const char *const *table = names;\nint counter = 5;\n\
         const char *name(int i) { return table[i]; }\n\
         int bump(void) { printf(\"bump\\n\"); return ++counter; }\n",
        &["-fPIC", "-O2"],
    );
    f.driver_link_ok("gcc", &["-shared", "-Wl,-z,relro", "l.o", "-o", "libl.so"]);
    for relro in f.segments("libl.so", "GNU_RELRO") {
        let end = relro.vaddr + relro.memsz;
        let ends_on_page = end % 0x1000 == 0;
        let ends_load = f.segments("libl.so", "LOAD").iter().any(|load| load.vaddr + load.memsz == end);
        assert!(ends_on_page || ends_load, "PT_GNU_RELRO ends mid-page: {relro:?}");
    }
    f.run_ok("strip", &["--strip-unneeded", "libl.so"]);
    f.write(
        "m.c",
        "#include <stdio.h>\nconst char *name(int);\nint bump(void);\n\
         int main(void) { int b = bump(); printf(\"%s %d\\n\", name(2), b); return 0; }\n",
    );
    f.run_ok("gcc", &["m.c", "libl.so", "-Wl,-rpath,.", "-o", "m"]);
    let out = f.exec("m");
    assert_eq!(stdout(&out), "bump\ngamma 6\n", "{}", stderr(&out));
}

const UNIQUE_CC: &str = "template <typename T> struct S {\n  static int value;\n  \
    static int get() { static int local = 7; return ++local + value; }\n};\n\
    template <typename T> int S<T>::value = 3;\nint use() { return S<int>::get(); }\n";

/// Gold PR 12010: gold 2.20 rejected STB_GNU_UNIQUE symbols ("unsupported
/// symbol binding"), which g++ emits for template statics. A shared
/// library defining them must link, export them as unique and work.
#[test]
fn pr_12010_gnu_unique_symbols_link_and_run() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc("g++", "u.cc", UNIQUE_CC, &["-fPIC", "-O2"]);
    assert!(f.readelf(&["-s"], "u.o").contains("UNIQUE"), "g++ emitted no STB_GNU_UNIQUE symbol");
    f.driver_link_ok("g++", &["-shared", "u.o", "-o", "libu.so"]);
    let dynsym = f.readelf(&["--dyn-syms"], "libu.so");
    for name in ["_ZN1SIiE5valueE", "_ZZN1SIiE3getEvE5local"] {
        let line = dynsym.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap();
        // Binding 10 is shown as UNIQUE, or as "<OS specific>: 10" without
        // ELFOSABI_GNU.
        assert!(line.contains("UNIQUE") || line.contains(": 10"), "{name} not unique: {line}");
    }
    f.write("m.cc", "#include <cstdio>\nint use();\nint main() { std::printf(\"%d\\n\", use()); }\n");
    f.driver_link_ok("g++", &["m.cc", "-L.", "-lu", "-Wl,-rpath,.", "-o", "m"]);
    assert_eq!(stdout(&f.exec("m")), "11\n");
}

/// Gold PR 12010 (follow-up): an output with STB_GNU_UNIQUE symbols must be
/// marked ELFOSABI_GNU, as gold (has_gnu_output_) and GNU ld do. The usual
/// driver link reads libc.so, a script with `OUTPUT_FORMAT(elf64-x86-64)`.
#[test]
#[ignore = "Bald follows LLD here (gold PR 12010): an OUTPUT_FORMAT in an input script (libc.so) drops ELFOSABI_GNU for unique symbols"]
fn pr_12010_gnu_unique_output_is_marked_gnu_osabi() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc("g++", "u.cc", UNIQUE_CC, &["-fPIC", "-O2"]);
    f.gold_ok(&["-shared", "u.o", "-o", "plain.so"]);
    assert_eq!(f.osabi("plain.so"), "UNIX - GNU");
    f.write("format.ld", "OUTPUT_FORMAT(elf64-x86-64)\n");
    f.gold_ok(&["-shared", "u.o", "format.ld", "-o", "script.so"]);
    assert_eq!(f.osabi("script.so"), "UNIX - GNU", "OUTPUT_FORMAT in an input script");
    f.driver_link_ok("g++", &["-shared", "u.o", "-o", "driver.so"]);
    assert_eq!(f.osabi("driver.so"), "UNIX - GNU", "g++ -shared");
}

/// Gold PR 12163: `--start-group --whole-archive t.a --no-whole-archive
/// --end-group` loaded the archive twice and reported "multiple definition
/// of 'foo()'". Each member must be included once.
#[test]
fn pr_12163_whole_archive_inside_group_is_loaded_once() {
    let Some(f) = Fixture::native(&["as", "ar"]) else { return };
    f.asm("dep", ".globl puts_stub\n.type puts_stub,@function\nputs_stub: ret\n");
    f.gold_ok(&["-shared", "-soname", "libdep.so", "dep.o", "-o", "libdep.so"]);
    let t = f.asm("t", ".globl _Z3foov\n.type _Z3foov,@function\n_Z3foov: jmp puts_stub@PLT\n");
    f.archive("t.a", &[&t]);
    let out = f.gold(&[
        "-z",
        "defs",
        "-shared",
        "-o",
        "t.so",
        "--start-group",
        "--whole-archive",
        "t.a",
        "--no-whole-archive",
        "--end-group",
        "libdep.so",
    ]);
    assert!(out.status.success(), "link failed:\n{}", stderr(&out));
    assert!(f.readelf(&["--dyn-syms"], "t.so").contains(" _Z3foov"), "foo() not exported");
}

/// Gold PR 12261 (and its duplicate 12262): `.symver original_foo,foo@`
/// (the base version, as the GNU ld manual documents) was rejected with
/// version "" undefined. `foo` must be exported unversioned (base version)
/// at `original_foo`, next to `foo@@VERS2` at `new_foo`.
#[test]
fn pr_12261_symver_to_base_version() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "v.c",
        "int original_foo(void) { return 1; }\nint new_foo(void) { return 2; }\n\
         __asm__(\".symver original_foo,foo@\");\n__asm__(\".symver new_foo,foo@@VERS2\");\n",
        &["-fPIC"],
    );
    f.write("v.map", "VERS2 { global: foo; };\n");
    f.gold_ok(&["-shared", "--version-script=v.map", "v.o", "-o", "libv.so"]);
    let dynsym = f.readelf(&["--dyn-syms"], "libv.so");
    let value = |name: &str| -> u64 {
        let line = dynsym.lines().find(|line| line.split_whitespace().nth(7) == Some(name));
        let line = line.unwrap_or_else(|| panic!("no {name} in .dynsym:\n{dynsym}"));
        u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
    };
    assert_eq!(value("foo"), value("original_foo"), "{dynsym}");
    assert_eq!(value("foo@@VERS2"), value("new_foo"), "{dynsym}");
    f.write("m.c", "int foo(void);\nint main(void) { return foo(); }\n");
    f.run_ok("gcc", &["m.c", "libv.so", "-Wl,-rpath,.", "-o", "m"]);
    assert_eq!(f.exec("m").status.code(), Some(2), "a new link binds to the default version");
}

/// Gold PR 12324: gold built shared libraries from non-PIC code containing
/// R_X86_64_PC32 / R_X86_64_32 references to preemptible symbols, which GNU
/// ld rejects ("recompile with -fPIC"). Both must be rejected.
#[test]
fn pr_12324_non_pic_relocs_in_shared_library_are_errors() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("pc32", "\t.data\n\t.globl var\nvar:\t.long 1\n\t.text\n\t.globl get\nget:\tmovl var(%rip), %eax\n\tret\n");
    f.asm("abs32", "\t.data\n\t.globl var\nvar:\t.long 1\n\t.long var\n");
    for (object, reloc) in [("pc32.o", "R_X86_64_PC32"), ("abs32.o", "R_X86_64_32")] {
        assert!(f.readelf(&["-r"], object).contains(reloc));
        let out = f.gold(&["-shared", object, "-o", "x.so"]);
        let text = rejected(&out, object);
        assert!(text.contains("var") && text.contains("fPIC"), "{object}: {text}");
    }
}

/// Gold PR 12386: gold rejected `--unresolved-symbols=ignore-in-shared-libs`
/// as an unknown option. It must be accepted and ignore only undefined
/// symbols of shared libraries (here libB.so's reference into the missing
/// libC.so), while undefined references from objects are still errors.
#[test]
fn pr_12386_unresolved_symbols_ignore_in_shared_libs() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("c", ".globl c_fn\nc_fn: ret\n");
    f.asm("b", ".globl b_fn\nb_fn: jmp c_fn@PLT\n");
    f.asm("a", ".globl _start\n_start: call b_fn\n");
    std::fs::create_dir_all(f.path("hidden")).unwrap();
    f.gold_ok(&["-shared", "c.o", "-soname", "libC.so", "-o", "hidden/libC.so"]);
    f.gold_ok(&["-shared", "b.o", "hidden/libC.so", "-soname", "libB.so", "-o", "libB.so"]);
    f.gold_ok(&["a.o", "libB.so", "--unresolved-symbols=ignore-in-shared-libs", "-o", "a1"]);
    let out = f.gold(&["a.o", "--unresolved-symbols=ignore-in-shared-libs", "-o", "a2"]);
    let text = rejected(&out, "undefined reference from an object");
    assert!(text.contains("b_fn"), "{text}");
    f.gold_ok(&["a.o", "--unresolved-symbols=ignore-in-object-files", "-o", "a3"]);
}
