//! Reproducers from open Mold linker issues (github.com/rui314/mold), run
//! against Bald to check that it does not share the bug. Each test names the
//! issue it comes from.

use super::*;

fn tool_available(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success())
}

/// Mold #509: `-r -flinker-output=nolto-rel` on GCC LTO objects did not run
/// the plugin, so GCC's whole-program pass (and its -Wsuggest-final-methods
/// warning) never ran and the output kept LTO IR instead of machine code.
#[test]
fn mold_509_relocatable_gcc_lto_link_runs_whole_program_pass() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-flto", "-Wsuggest-final-methods"];
    let object = compile_with(
        &t,
        "g++",
        &flags,
        "partial.cc",
        "class Container { public: virtual ~Container(); };\nclass List : public Container {};\nstatic List cache[256];\nint main(void) { return 0; }\n",
    );
    let partial = t.path("partial-rel.o");
    let out = output_ok(
        with_bald("g++", &t)
            .args(flags)
            .args(["-r", "-nostdlib", "-flinker-output=nolto-rel"])
            .arg(&object)
            .arg("-o")
            .arg(&partial),
        "g++ -r",
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("-Wsuggest-final-methods"), "the LTO plugin did not run: {stderr}");
    let sections = readelf_ok(&["-SW"], &partial);
    assert!(!sections.contains(".gnu.lto_"), "nolto-rel output kept LTO IR: {sections}");
    assert!(sections.contains(".text"), "{sections}");
}

/// Mold #957: `-r` on a `-g` object wrote a `.debug_aranges` relocation
/// against a symbol index past the end of `.symtab`; GNU ld rejected the
/// output ("bad reloc symbol index") and Mold crashed relinking it.
#[test]
fn mold_957_relocatable_debug_relocations_name_valid_symbols() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = compile_with(&t, "gcc", &["-g"], "a.c", "int main() {\n    return 0;\n}\n");
    for lld in [false, true] {
        let partial = t.path("a2.o");
        checked(Command::new(personality_linker(&t, lld)).arg("-r").arg(&object).arg("-o").arg(&partial));
        // The system GNU ld checks every relocation's symbol index.
        let gnu = t.path("gnu.out");
        output_ok(Command::new("gcc").arg(&partial).arg("-o").arg(&gnu), "gcc with GNU ld");
        assert_eq!(run(&gnu).status.code(), Some(0));
        let program = t.path("bald.out");
        output_ok(with_bald("gcc", &t).arg(&partial).arg("-o").arg(&program), "gcc with Bald");
        assert_eq!(run(&program).status.code(), Some(0));
    }
}

/// Mold #1311: GCC debug info in `lib.o` refers to the VTT of a class whose
/// COMDAT group Clang's `main.o` provided first. Mold reported the
/// `.debug_loclists` reference to the discarded copy as an ODR violation;
/// references from debug sections must resolve to a tombstone instead.
#[test]
fn mold_1311_debug_reference_to_discarded_comdat_vtt_links() {
    if !elf_x86_64_host() || !tool_available("clang++") {
        return;
    }
    let t = TestDir::new();
    write(&t, "s.hpp", "#include <ostream>\nstruct S : std::ostream { S() : std::ostream(nullptr) {} };\n");
    let lib = compile_with(&t, "g++", &["-g", "-O1"], "lib.cpp", "#include \"s.hpp\"\nvoid f() { S s; }\n");
    let main = compile_with(&t, "clang++", &["-O1"], "main.cpp", "#include \"s.hpp\"\nint main() { S s; return 0; }\n");
    for lld in [false, true] {
        let program = t.path("a.out");
        output_ok(
            Command::new("clang++")
                .arg(format!("--ld-path={}", personality_linker(&t, lld).display()))
                .arg(&main)
                .arg(&lib)
                .arg("-o")
                .arg(&program),
            "clang++",
        );
        assert_eq!(run(&program).status.code(), Some(0));
    }
}

/// Mold #1358: LLVM bitcode objects linked without `-plugin` made Mold
/// dlopen an empty plugin path and fail with "failed to load plugin :
/// ...: undefined symbol: onload". The link must either work (Bald reads
/// bitcode itself, as LLD does) or fail with a diagnostic about the input.
#[test]
fn mold_1358_bitcode_inputs_without_a_plugin() {
    if !elf_x86_64_host() || !tool_available("clang") {
        return;
    }
    let t = TestDir::new();
    let object = compile_with(&t, "clang", &["-flto=thin"], "a.c", "int main(void) { return 0; }\n");
    for lld in [false, true] {
        let program = t.path("a.out");
        let out = Command::new("clang")
            .arg(format!("--ld-path={}", personality_linker(&t, lld).display()))
            .arg(&object)
            .arg("-o")
            .arg(&program)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.contains("onload") && !stderr.contains("panicked"), "{stderr}");
        if out.status.success() {
            assert_eq!(run(&program).status.code(), Some(0));
        } else {
            assert!(stderr.contains("a.o"), "{stderr}");
        }
    }
}

/// Mold #1095: elflint rejected Mold output because merged output sections
/// (`.rodata.cst*`, `.rodata.str*`, `.comment`, `.debug_str`, ...) kept
/// SHF_MERGE with an sh_entsize of 0.
#[test]
fn mold_1095_merge_sections_have_an_entry_size() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "p.c",
        "#include <stdio.h>\nstatic __thread int counter;\ndouble scale(double x) { return x * 3.25 + 1.5; }\nint main(void) { counter++; printf(\"%f %d\\n\", scale(2.0), counter); return 0; }\n",
    );
    for lld in [false, true] {
        let program = t.path("p.out");
        output_ok(
            personality_driver(&t, "gcc", lld).args(["-g", "-O2"]).arg(t.path("p.c")).arg("-o").arg(&program),
            "gcc",
        );
        assert_eq!(run(&program).status.code(), Some(0));
        let sections = readelf_ok(&["-SW"], &program);
        let mut merged = 0;
        for line in sections.lines().filter(|line| line.trim_start().starts_with('[')) {
            let fields: Vec<&str> = line.split(']').nth(1).unwrap_or("").split_whitespace().collect();
            // Name, type, address, offset, size, entsize, flags, ...
            if fields.len() > 6 && fields[6].contains('M') {
                merged += 1;
                assert_ne!(u64::from_str_radix(fields[5], 16).unwrap(), 0, "lld={lld}: {line}\n{sections}");
            }
        }
        assert!(merged > 0, "{sections}");
    }
}

/// Mold #1764: with `-Ttext=0x280000` a non-PIE program's 1 MiB `.rodata`
/// table (from 0x200600) came to hold `.text`'s segment at 0x280000, with no
/// diagnostic, and the table read back corrupted. Loadable segments must not
/// overlap, and the table must read back intact.
#[test]
fn mold_1764_ttext_does_not_overlap_other_segments() {
    if !elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "table.c",
        "static const unsigned char table[1 << 20] = {1};\n\
         int main(void) {\n    const volatile unsigned char *bytes = table;\n    unsigned sum = 0;\n\
         for (unsigned i = 0; i < sizeof table; ++i)\n        sum += bytes[i];\n    return sum != 1;\n}\n",
    );
    for lld in [false, true] {
        let program = t.path("table.out");
        output_ok(
            personality_driver(&t, "gcc", lld)
                .args(["-no-pie", "-Wl,-Ttext=0x280000"])
                .arg(t.path("table.c"))
                .arg("-o")
                .arg(&program),
            "gcc -Ttext",
        );
        let headers = readelf_ok(&["-lW"], &program);
        let mut loads: Vec<(u64, u64)> = headers
            .lines()
            .filter(|line| line.trim_start().starts_with("LOAD"))
            .map(|line| {
                // LOAD offset vaddr paddr filesz memsz flags... align
                let fields: Vec<&str> = line.split_whitespace().collect();
                let hex = |field: &str| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
                (hex(fields[2]), hex(fields[2]) + hex(fields[5]))
            })
            .collect();
        loads.sort();
        for pair in loads.windows(2) {
            assert!(pair[0].1 <= pair[1].0, "lld={lld}: overlapping PT_LOADs {pair:x?}\n{headers}");
        }
        assert_eq!(run(&program).status.code(), Some(0), "lld={lld}: the table was corrupted\n{headers}");
    }
}

/// Mold #1760: a quoted version-script name holding a backslash,
/// `"a\b"`, was looked up as `a\\b`, so the object's `a\b` got no version
/// ("symbol not found") and was not exported. It must be exported as
/// `a\b@@V1`.
#[test]
fn mold_1760_quoted_version_script_name_with_a_backslash() {
    if !elf_x86_64_host() || !tool_available("clang") {
        eprintln!("skipping: needs an x86-64 Linux ELF host and clang");
        return;
    }
    let t = TestDir::new();
    // The C string "a\\b" is the three-character symbol a\b.
    let object = compile_with(
        &t,
        "clang",
        &["-fPIC"],
        "symbol.c",
        "int f(void) __asm__(\"a\\\\b\");\nint f(void) { return 1; }\n",
    );
    write(&t, "version.map", "V1 { global: \"a\\b\"; local: *; };\n");
    for lld in [false, true] {
        let library = t.path("backslash.so");
        checked(
            Command::new(personality_linker(&t, lld))
                .arg("-shared")
                .arg(format!("--version-script={}", t.path("version.map").display()))
                .arg(&object)
                .arg("-o")
                .arg(&library),
        );
        let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &library);
        assert!(dynsyms.lines().any(|line| line.ends_with(" a\\b@@V1")), "lld={lld}:\n{dynsyms}");
    }
}

/// Mold #1758: a weak definition (`sig = 2`) overrode another object's
/// COMMON `sig` in either input order, so `main` returned 2. A COMMON
/// symbol beats a weak definition (gABI, GNU ld, LLD): `main` returns 0.
#[test]
fn mold_1758_common_symbol_beats_a_weak_definition() {
    if !elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return;
    }
    let t = TestDir::new();
    let common = compile_with(&t, "gcc", &["-fcommon"], "common.c", "int sig;\n");
    let weak = compile_with(&t, "gcc", &[], "weak.c", "__attribute__((weak)) int sig = 2;\n");
    let main = compile_with(&t, "gcc", &[], "main.c", "extern int sig;\nint main(void) { return sig; }\n");
    for lld in [false, true] {
        for order in [[&common, &weak], [&weak, &common]] {
            let program = t.path("common.out");
            output_ok(personality_driver(&t, "gcc", lld).arg(&main).args(order).arg("-o").arg(&program), "gcc");
            assert_eq!(run(&program).status.code(), Some(0), "lld={lld} {order:?}: the weak definition won");
        }
    }
}

/// Mold #1756: `-r` cleared SHF_GNU_RETAIN on input sections, so a later
/// `--gc-sections` link could discard them. A relocatable link must keep
/// the flag (GNU ld, LLD).
#[test]
fn mold_1756_relocatable_link_keeps_shf_gnu_retain() {
    if !elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return;
    }
    let t = TestDir::new();
    let object =
        compile_with(&t, "cc", &[], "retain.s", ".section .keep,\"aR\",@progbits\n.globl kept\nkept:\n.byte 1\n");
    for lld in [false, true] {
        let partial = t.path("retain-r.o");
        checked(Command::new(personality_linker(&t, lld)).arg("-r").arg(&object).arg("-o").arg(&partial));
        let sections = readelf_ok(&["-SW"], &partial);
        let line = sections.lines().find(|line| line.contains(" .keep ")).expect(".keep");
        // Name, type, address, offset, size, entsize, flags, ...
        let fields: Vec<&str> = line.split(']').nth(1).unwrap_or("").split_whitespace().collect();
        assert!(fields[6].contains('R'), "lld={lld}: {line}");
    }
}

/// Mold #1742: `libdep.so`'s reference to `s`, which `lib.a(a.o)` (extracted
/// for `fa`) and `libbase.so` define weakly, made Mold extract the unrelated
/// earlier member `lib.a(b.o)`, which also defines `s` weakly but calls a
/// symbol nothing defines: "undefined symbol: missing". A shared library's
/// reference to an already defined name extracts nothing, so the link
/// succeeds.
#[test]
fn mold_1742_shared_library_reference_extracts_no_archive_member() {
    if !elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return;
    }
    let t = TestDir::new();
    let dir = t.dir.path();
    let shared = |name: &str, source: &str, extra: &[&str]| {
        write(&t, &format!("{name}.c"), source);
        output_ok(
            Command::new("gcc")
                .args(["-shared", "-fPIC"])
                .arg(t.path(&format!("{name}.c")))
                .arg("-o")
                .arg(t.path(&format!("lib{name}.so")))
                .args(extra),
            "gcc -shared",
        );
    };
    shared("base", "__attribute__((weak)) void s(void) {}\nvoid base(void) { s(); }\n", &[]);
    shared("dep", "void s(void);\nvoid dep(void) { s(); }\n", &["-L", dir.to_str().unwrap(), "-lbase"]);
    let b = compile_with(
        &t,
        "gcc",
        &[],
        "b.c",
        "__attribute__((weak)) void s(void) {}\nvoid missing(void);\nvoid fb(void) { missing(); }\n",
    );
    let a = compile_with(&t, "gcc", &[], "a.c", "__attribute__((weak)) void s(void) {}\nvoid fa(void) { s(); }\n");
    let main = compile_with(
        &t,
        "gcc",
        &[],
        "main.c",
        "void fa(void); void dep(void);\nint main(void) { fa(); dep(); return 0; }\n",
    );
    let archive = t.path("lib.a");
    checked(Command::new("ar").arg("rcs").arg(&archive).arg(&b).arg(&a));
    for lld in [false, true] {
        let program = t.path("m.out");
        output_ok(
            personality_driver(&t, "gcc", lld)
                .arg(&main)
                .arg(&archive)
                .args(["-L", dir.to_str().unwrap(), "-ldep", "-lbase", "-o"])
                .arg(&program),
            "gcc",
        );
        assert_eq!(run_with_library_path(&program, dir).status.code(), Some(0), "lld={lld}");
    }
}

/// Mold #1543: `-r` dropped the versions of `.symver` definitions
/// (`foo@VER_1`, `foo@@VER_2` became two plain `foo`), so glibc's libc.so
/// lost its compat versions ("undefined symbol: dlerror, version
/// GLIBC_2.34"). The `-r` output must keep both versioned names, and a
/// shared library linked from it must export them.
#[test]
fn mold_1543_relocatable_link_keeps_symver_versions() {
    if !elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return;
    }
    let t = TestDir::new();
    let object = compile_with(
        &t,
        "gcc",
        &["-fPIC"],
        "versions.c",
        "int impl1(void) { return 1; }\nint impl2(void) { return 2; }\n\
         __asm__(\".symver impl1, foo@VER_1\");\n__asm__(\".symver impl2, foo@@VER_2\");\n",
    );
    write(&t, "versions.map", "VER_1 { global: foo; };\nVER_2 { global: foo; } VER_1;\n");
    let defines = |listing: &str, name: &str| {
        listing.lines().any(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            fields.len() >= 8 && fields[7] == name && fields[6] != "UND"
        })
    };
    for lld in [false, true] {
        let partial = t.path("versions-r.o");
        checked(Command::new(personality_linker(&t, lld)).arg("-r").arg(&object).arg("-o").arg(&partial));
        let symbols = readelf_ok(&["-sW"], &partial);
        for name in ["foo@VER_1", "foo@@VER_2"] {
            assert!(defines(&symbols, name), "lld={lld}: -r lost {name}\n{symbols}");
        }
        let library = t.path("versions.so");
        checked(
            Command::new(personality_linker(&t, lld))
                .arg("-shared")
                .arg(format!("--version-script={}", t.path("versions.map").display()))
                .arg(&partial)
                .arg("-o")
                .arg(&library),
        );
        let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &library);
        for name in ["foo@VER_1", "foo@@VER_2"] {
            assert!(defines(&dynsyms, name), "lld={lld}: {name} not exported\n{dynsyms}");
        }
    }
}
