//! Reproducers from open Mold linker issues (github.com/rui314/mold), run
//! against Bald to check that it does not share the bug. Each test names the
//! issue it comes from.

use super::*;

/// Clang takes `--target=<triple>`, not `--target <triple>`.
fn clang_targets(target: &str) -> bool {
    let Ok(probe) = tempfile::tempdir() else {
        return false;
    };
    Command::new("clang")
        .arg(format!("--target={target}"))
        .args(["-c", "-x", "assembler", "/dev/null", "-o"])
        .arg(probe.path().join("probe.o"))
        .output()
        .is_ok_and(|out| out.status.success())
}

/// Link `object` into a shared library with Bald's LLD (or GNU)
/// personality: the local-exec `relocation` must be refused by name.
#[track_caller]
fn assert_refuses_local_exec_in_shared(t: &TestDir, lld: bool, object: &Path, relocation: &str) {
    let out = Command::new(personality_linker(t, lld))
        .arg("-shared")
        .arg(object)
        .arg("-o")
        .arg(t.path("le.so"))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.code() == Some(1) && stderr.contains(relocation) && !stderr.contains("panicked"),
        "lld={lld} {relocation}: {:?}\n{stderr}",
        out.status
    );
}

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

/// Mold #1770: `-r --build-id` exited 0 but wrote no `.note.gnu.build-id`
/// section and no NT_GNU_BUILD_ID note. GNU ld and LLD write one of each,
/// with a digest of the requested length.
#[test]
fn mold_1770_relocatable_link_writes_the_requested_build_id() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = compile_with(&t, "gcc", &[], "repro.c", "int repro_symbol(void) { return 0; }\n");
    for lld in [false, true] {
        for (style, digits) in [("--build-id", 40), ("--build-id=sha1", 40), ("--build-id=md5", 32)] {
            let partial = t.path("partial.o");
            checked(Command::new(personality_linker(&t, lld)).args(["-r", style]).arg(&object).arg("-o").arg(&partial));
            assert!(readelf_ok(&["-h"], &partial).contains("REL (Relocatable file)"));
            let sections = readelf_ok(&["-SW"], &partial);
            assert_eq!(sections.matches(".note.gnu.build-id").count(), 1, "lld={lld} {style}: {sections}");
            let notes = readelf_ok(&["-n"], &partial);
            let ids: Vec<&str> = notes.lines().filter_map(|line| line.trim().strip_prefix("Build ID: ")).collect();
            assert!(ids.len() == 1 && ids[0].len() == digits, "lld={lld} {style}: {notes}");
        }
    }
}

/// Mold #1769: `-r` listed a COMDAT group's relocation section
/// (`.rela.data.pointer`) in the output SHT_GROUP but dropped its SHF_GROUP
/// flag (`I` instead of `IG`). Every section a group lists must carry
/// SHF_GROUP, as in GNU ld's and LLD's output.
#[test]
fn mold_1769_relocatable_group_members_keep_shf_group() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = compile_with(
        &t,
        "gcc",
        &[],
        "repro.s",
        ".section .data.pointer,\"awG\",@progbits,signature,comdat\n.quad payload\n\
         .section .data.payload,\"awG\",@progbits,signature,comdat\npayload: .quad 1\n\
         .section .rodata.signature,\"aG\",@progbits,signature,comdat\n.weak signature\nsignature: .byte 0\n",
    );
    for lld in [false, true] {
        let partial = t.path("partial.o");
        checked(Command::new(personality_linker(&t, lld)).arg("-r").arg(&object).arg("-o").arg(&partial));
        // `[index] rest` rows of readelf's section and group tables.
        let rows = |text: &str| -> Vec<(usize, String)> {
            text.lines()
                .filter_map(|line| {
                    let (index, rest) = line.trim().strip_prefix('[')?.split_once(']')?;
                    Some((index.trim().parse().ok()?, rest.to_owned()))
                })
                .collect()
        };
        let groups = readelf_ok(&["-gW"], &partial);
        let members = rows(&groups);
        assert!(members.iter().any(|(_, name)| name.trim() == ".rela.data.pointer"), "lld={lld}: {groups}");
        let sections = readelf_ok(&["-SW"], &partial);
        let headers = rows(&sections);
        for (index, name) in &members {
            let (_, header) = headers.iter().find(|(i, _)| i == index).expect("group member's header");
            // Name, type, address, offset, size, entsize, flags, link, info, align.
            let fields: Vec<&str> = header.split_whitespace().collect();
            let flags = if fields.len() == 10 { fields[6] } else { "" };
            assert!(flags.contains('G'), "lld={lld}: group member {} lacks SHF_GROUP:\n{sections}", name.trim());
        }
    }
}

/// Mold #1768: an i386 shared object whose only input is a COMMON symbol
/// aligned to 8192 got a writable PT_LOAD with p_align 0x2000 but p_offset
/// 0x188 and p_vaddr 0x1188: not congruent modulo p_align.
#[test]
fn mold_1768_i386_overaligned_common_keeps_load_segments_congruent() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = compile_with(&t, "gcc", &["-m32"], "common.s", ".comm aligned_common,4,8192\n");
    let hex = |field: &str| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
    for lld in [false, true] {
        let library = t.path("common.so");
        checked(
            Command::new(personality_linker(&t, lld))
                .args(["-m", "elf_i386", "-shared", "--gc-sections", "--emit-relocs", "--hash-style=both"])
                .args(["-z", "relro", "-z", "now"])
                .arg(&object)
                .arg("-o")
                .arg(&library),
        );
        let headers = readelf_ok(&["-lW"], &library);
        for load in headers.lines().filter(|line| line.trim_start().starts_with("LOAD ")) {
            // Type, offset, vaddr, ..., align (flags may contain spaces).
            let fields: Vec<&str> = load.split_whitespace().collect();
            let align = hex(fields.last().unwrap());
            if align > 1 {
                assert_eq!(hex(fields[1]) % align, hex(fields[2]) % align, "lld={lld}: incongruent {load}\n{headers}");
            }
        }
        let symbols = readelf_ok(&["--dyn-syms", "-W"], &library);
        let value = symbols
            .lines()
            .find_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                (fields.last() == Some(&"aligned_common")).then(|| hex(fields[1]))
            })
            .unwrap_or_else(|| panic!("lld={lld}: no aligned_common in\n{symbols}"));
        assert_eq!(value % 8192, 0, "lld={lld}: {symbols}");
    }
}

/// Mold #1766: an R_RISCV_TPREL_LO12_I (or _S) with no TPREL_HI20 beside it
/// linked into a shared object with the link-time TP offset, and neither
/// DF_STATIC_TLS nor a dynamic TLS relocation, although TPREL_HI20 alone is
/// refused. LLD 23 refuses every one of them in shared output; GNU ld 2.44
/// links the LO12 forms silently, as Mold did, which is a GNU ld bug, so
/// both personalities must refuse them.
#[test]
fn mold_1766_riscv_tprel_lo12_is_refused_in_shared_output() {
    if !clang_targets("riscv64-linux-gnu") {
        eprintln!("skipping: clang cannot target riscv64-linux-gnu");
        return;
    }
    let t = TestDir::new();
    for (relocation, instruction) in
        [("R_RISCV_TPREL_LO12_I", "lw a0, 0(tp)"), ("R_RISCV_TPREL_LO12_S", "sw a0, 0(tp)")]
    {
        let object = compile_with(
            &t,
            "clang",
            &["--target=riscv64-linux-gnu", "-march=rv64gc", "-mabi=lp64d"],
            "le.s",
            &format!(
                ".option norelax\n.text\n.globl probe\n.type probe,@function\nprobe:\n.reloc ., {relocation}, tvar\n{instruction}\nret\n\
                 .section .tdata,\"awT\",@progbits\n.globl tvar\n.type tvar,@tls_object\ntvar: .dword 7\n.size tvar, 8\n"
            ),
        );
        for lld in [false, true] {
            assert_refuses_local_exec_in_shared(&t, lld, &object, relocation);
        }
    }
}

/// Mold #1765: Mold refused AArch64 local-exec relocations such as
/// R_AARCH64_TLSLE_ADD_TPREL_LO12_NC in shared output, but linked
/// R_AARCH64_TLSLE_ADD_TPREL_HI12 with the link-time TP offset and neither
/// DF_STATIC_TLS nor a dynamic TLS relocation. LLD 23 refuses both. GNU ld
/// 2.44 links both silently, and the library then reads the executable's
/// thread-locals; Bald's GNU personality copies that bug, so only the LLD
/// personality is checked for now.
#[test]
fn mold_1765_aarch64_tlsle_hi12_is_refused_in_shared_output() {
    if !clang_targets("aarch64-linux-gnu") {
        eprintln!("skipping: clang cannot target aarch64-linux-gnu");
        return;
    }
    let t = TestDir::new();
    for (relocation, instruction) in [
        ("R_AARCH64_TLSLE_ADD_TPREL_HI12", "add x0, x1, #0, lsl #12"),
        ("R_AARCH64_TLSLE_ADD_TPREL_LO12_NC", "add x0, x1, #0"),
    ] {
        let object = compile_with(
            &t,
            "clang",
            &["--target=aarch64-linux-gnu"],
            "le.s",
            &format!(
                ".text\n.globl probe\n.type probe,%function\nprobe:\nmrs x1, tpidr_el0\n.reloc ., {relocation}, tvar\n{instruction}\nret\n\
                 .section .tdata,\"awT\",%progbits\n.globl tvar\n.type tvar,%tls_object\ntvar: .xword 7\n.size tvar, 8\n"
            ),
        );
        assert_refuses_local_exec_in_shared(&t, true, &object, relocation);
    }
}

/// Mold #1797: `.rela.plt` named `.got.plt` in its sh_info but lacked
/// SHF_INFO_LINK (flags `A` where GNU ld and LLD write `AI`). Every
/// relocation section whose sh_info is a section index carries the flag.
#[test]
fn mold_1797_rela_plt_has_the_info_link_flag() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "main.c", "#include <stdio.h>\nint main(void) { return puts(\"plt\") < 0; }\n");
    for lld in [false, true] {
        for mode in [&["-pie"][..], &["-no-pie"], &["-shared", "-fPIC"]] {
            let image = t.path("out");
            output_ok(
                personality_driver(&t, "gcc", lld).arg("-O2").args(mode).arg(t.path("main.c")).arg("-o").arg(&image),
                "gcc",
            );
            let sections = readelf_ok(&["-SW"], &image);
            let mut plt = false;
            for line in sections.lines().filter(|line| line.contains(" RELA ") || line.contains(" REL ")) {
                // ... Flg Lk Inf Al.
                let fields: Vec<&str> = line.split_whitespace().collect();
                let &[.., flags, _, info, _] = fields.as_slice() else {
                    panic!("{line}");
                };
                plt |= line.contains(" .rela.plt ");
                if info != "0" {
                    assert!(flags.contains('I'), "lld={lld} {mode:?}: {line}\n{sections}");
                }
            }
            assert!(plt, "lld={lld} {mode:?}: no .rela.plt\n{sections}");
        }
    }
}

/// Mold #1796: `--retain-symbols-file` naming a function that
/// `--gc-sections` collected made Mold panic while writing `.symtab`. The
/// link succeeds, and the collected function leaves no symbol behind.
#[test]
fn mold_1796_retain_symbols_file_names_a_collected_function() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = compile_with(
        &t,
        "cc",
        &["-std=c17", "-ffunction-sections"],
        "repro.c",
        "int unused(void) { return 7; }\nint main(void) { return 0; }\n",
    );
    write(&t, "retain.txt", "unused\n");
    for lld in [false, true] {
        let program = t.path("program");
        output_ok(
            personality_driver(&t, "cc", lld)
                .arg(&object)
                .arg("-Wl,--gc-sections")
                .arg(format!("-Wl,--retain-symbols-file={}", t.path("retain.txt").display()))
                .arg("-o")
                .arg(&program),
            "cc",
        );
        assert_eq!(run(&program).status.code(), Some(0), "lld={lld}");
        let symbols = readelf_ok(&["-sW"], &program);
        assert!(!symbols.lines().any(|line| line.ends_with(" unused")), "lld={lld}: {symbols}");
    }
}

/// Mold #1792: `--defsym sym=-1` failed with "undefined symbol: -1" (as did
/// `+1` and `0-1`): only an unsigned number counted as a value. GNU ld and
/// LLD evaluate the expression and define an absolute symbol.
#[test]
fn mold_1792_defsym_accepts_signed_values() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = compile_with(&t, "cc", &["-fPIC"], "t.c", "int x;\n");
    for lld in [false, true] {
        for (expression, value) in [("-1", u64::MAX), ("+1", 1), ("0-1", u64::MAX), ("-0x10", u64::MAX - 15)] {
            let library = t.path("t.so");
            checked(
                Command::new(personality_linker(&t, lld))
                    .arg("-shared")
                    .arg(&object)
                    .arg("--defsym")
                    .arg(format!("sym={expression}"))
                    .arg("-o")
                    .arg(&library),
            );
            let symbols = readelf_ok(&["-sW"], &library);
            let line = symbols
                .lines()
                .find(|line| line.ends_with(" sym"))
                .unwrap_or_else(|| panic!("lld={lld} sym={expression}: {symbols}"));
            let fields: Vec<&str> = line.split_whitespace().collect();
            assert_eq!(
                (u64::from_str_radix(fields[1], 16).unwrap(), fields[6]),
                (value, "ABS"),
                "lld={lld} sym={expression}: {line}"
            );
        }
    }
}

/// Mold #1789: a local-exec (R_X86_64_TPOFF32) reference to a thread-local
/// only a shared library defines linked silently, with TP offset 0 and no
/// PT_TLS, so the program read the TCB. The loader picks a library
/// variable's offset; GNU ld and LLD refuse the link.
#[test]
fn mold_1789_local_exec_tls_against_a_library_variable_is_refused() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let provider = compile_with(&t, "gcc", &["-fPIC"], "provider.c", "_Thread_local int tvar = 37;\n");
    let consumer = compile_with(
        &t,
        "gcc",
        &["-fPIE", "-ftls-model=local-exec"],
        "consumer.c",
        "extern _Thread_local int tvar;\nint main(void) { return tvar == 37 ? 0 : 1; }\n",
    );
    assert!(readelf_ok(&["-rW"], &consumer).contains("R_X86_64_TPOFF32"));
    let library = t.path("libt.so");
    output_ok(
        Command::new("gcc").args(["-shared", "-Wl,-soname,libt.so"]).arg(&provider).arg("-o").arg(&library),
        "gcc -shared",
    );
    for lld in [false, true] {
        for mode in ["-pie", "-no-pie"] {
            let out = personality_driver(&t, "gcc", lld)
                .arg(mode)
                .arg(&consumer)
                .arg(&library)
                .arg("-o")
                .arg(t.path("out"))
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success() && stderr.contains("R_X86_64_TPOFF32") && stderr.contains("tvar"),
                "lld={lld} {mode}: {stderr}"
            );
        }
    }
}

/// Mold #1786: `-r` turned `GLOBAL HIDDEN UND hfn` into `GLOBAL DEFAULT
/// UND`, so a later final link bound the hidden reference to a shared
/// library's definition, which linking the original objects refuses.
#[test]
fn mold_1786_relocatable_link_keeps_hidden_undefined_symbols_hidden() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O0", "-fPIC"];
    let reference = compile_with(
        &t,
        "gcc",
        &flags,
        "ref.c",
        "extern int hfn(void) __attribute__((visibility(\"hidden\")));\nint call_hidden(void) { return hfn(); }\n",
    );
    let pad = compile_with(&t, "gcc", &flags, "pad.c", "int unrelated(void) { return 7; }\n");
    let definition = compile_with(&t, "gcc", &flags, "def.c", "int hfn(void) { return 42; }\n");
    let main = compile_with(
        &t,
        "gcc",
        &["-O0", "-fPIE"],
        "use.c",
        "int call_hidden(void);\nint main(void) { return call_hidden(); }\n",
    );
    let library = t.path("libdef.so");
    output_ok(
        Command::new("gcc").args(["-shared", "-Wl,-soname,libdef.so"]).arg(&definition).arg("-o").arg(&library),
        "gcc -shared",
    );
    for lld in [false, true] {
        let partial = t.path("partial.o");
        checked(Command::new(personality_linker(&t, lld)).arg("-r").arg(&reference).arg(&pad).arg("-o").arg(&partial));
        let symbols = readelf_ok(&["-sW"], &partial);
        let line = symbols.lines().find(|line| line.ends_with(" hfn")).unwrap_or_else(|| panic!("{symbols}"));
        assert!(line.contains(" HIDDEN ") && line.contains(" UND "), "lld={lld}: {line}");
        let out = personality_driver(&t, "gcc", lld)
            .arg("-pie")
            .arg(&main)
            .arg(&partial)
            .arg(&library)
            .arg("-o")
            .arg(t.path("after-r"))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && stderr.contains("hfn"),
            "lld={lld}: a hidden reference bound to libdef.so: {stderr}"
        );
    }
}

/// Mold #1788: `-r` merged two undefined references to `sig` by input
/// order: weak then strong gave `WEAK UND`, and non-TLS then TLS gave
/// `NOTYPE UND`. A TLS and a non-TLS reference to one name cannot both be
/// right: GNU ld 2.44 refuses the mix in either order, in `-r` and
/// `-shared`. LLD 23 accepts one order and then reads garbage through the
/// non-TLS reference, and fails the other with a bogus "R_X86_64_TLSGD out
/// of range", so both personalities must refuse the mix.
#[test]
fn mold_1788_merged_undefined_references_do_not_depend_on_order() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O0", "-fPIC"];
    let strong =
        compile_with(&t, "gcc", &flags, "strong.c", "extern int sig;\nint strong_read(void) { return sig; }\n");
    let weak = compile_with(
        &t,
        "gcc",
        &flags,
        "weak.c",
        "extern __attribute__((weak)) int sig;\nint weak_read(void) { return sig ? sig : 0; }\n",
    );
    let tls =
        compile_with(&t, "gcc", &flags, "tls.c", "extern _Thread_local int sig;\nint tls_read(void) { return sig; }\n");
    let ordinary =
        compile_with(&t, "gcc", &flags, "ordinary.c", "extern int sig;\nint obj_read(void) { return sig; }\n");
    let partial = t.path("partial.o");
    for lld in [false, true] {
        for inputs in [[&strong, &weak], [&weak, &strong]] {
            checked(Command::new(personality_linker(&t, lld)).arg("-r").args(inputs).arg("-o").arg(&partial));
            let symbols = readelf_ok(&["-sW"], &partial);
            let line = symbols.lines().find(|line| line.ends_with(" sig")).unwrap_or_else(|| panic!("{symbols}"));
            assert!(line.contains(" GLOBAL ") && line.contains(" UND "), "lld={lld} {inputs:?}: {line}");
        }
        for output in ["-r", "-shared"] {
            for inputs in [[&tls, &ordinary], [&ordinary, &tls]] {
                let out = Command::new(personality_linker(&t, lld))
                    .arg(output)
                    .args(inputs)
                    .arg("-o")
                    .arg(t.path("mixed.out"))
                    .output()
                    .unwrap();
                let stderr = String::from_utf8_lossy(&out.stderr);
                assert!(!out.status.success() && stderr.contains("sig"), "lld={lld} {output} {inputs:?}: {stderr}");
            }
        }
    }
}

/// Mold #1765, GNU personality: GNU ld 2.44 links AArch64 local-exec
/// relocations into a shared library, which then reads the executable's
/// thread-locals instead of its own. Bald's GNU personality must refuse
/// them as the LLD personality does.
#[test]
fn mold_1765_gnu_personality_refuses_aarch64_tlsle_in_shared_output() {
    if !clang_targets("aarch64-linux-gnu") {
        return;
    }
    let t = TestDir::new();
    for (relocation, instruction) in [
        ("R_AARCH64_TLSLE_ADD_TPREL_HI12", "add x0, x1, #0, lsl #12"),
        ("R_AARCH64_TLSLE_ADD_TPREL_LO12_NC", "add x0, x1, #0"),
    ] {
        let object = compile_with(
            &t,
            "clang",
            &["--target=aarch64-linux-gnu"],
            "le.s",
            &format!(
                ".text\n.globl probe\n.type probe,%function\nprobe:\nmrs x1, tpidr_el0\n.reloc ., {relocation}, tvar\n{instruction}\nret\n\
                 .section .tdata,\"awT\",%progbits\n.globl tvar\n.type tvar,%tls_object\ntvar: .xword 7\n.size tvar, 8\n"
            ),
        );
        assert_refuses_local_exec_in_shared(&t, false, &object, relocation);
    }
}

/// Mold #1791, LLD personality: LLD 23 links a hard-float caller with a
/// soft-float callee without a word, and the program computes the wrong
/// result. Bald's LLD personality must refuse the mix as its GNU one does.
#[test]
fn mold_1791_lld_personality_refuses_hard_and_soft_float_objects() {
    if !tool_available("arm-linux-gnueabihf-gcc") {
        return;
    }
    let t = TestDir::new();
    let provider = compile_with(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-O2", "-mfloat-abi=soft"],
        "provider.c",
        "float add_one(float value) { return value + 1.0f; }\n",
    );
    let main = compile_with(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-O2", "-mfloat-abi=hard"],
        "main.c",
        "float add_one(float);\nint main(void) { return add_one(41.0f) == 42.0f ? 0 : 1; }\n",
    );
    for args in [&["-no-pie"][..], &["-nostdlib", "-r"]] {
        let out = personality_driver(&t, "arm-linux-gnueabihf-gcc", true)
            .args(args)
            .arg(&main)
            .arg(&provider)
            .arg("-o")
            .arg(t.path("mixed"))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains("VFP"), "{args:?}: {stderr}");
    }
}

/// Mold #1762: `--icf` folded `bar` into the identical `foo` and dropped
/// `bar`'s `.symtab` entry (`.dynsym` kept it). LLD 23 and gold keep both
/// names in `.symtab`, at the folded address.
#[test]
fn mold_1762_icf_keeps_symtab_entries_of_folded_functions() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = compile_with(
        &t,
        "gcc",
        &["-fPIC", "-O1", "-ffunction-sections"],
        "icf.c",
        "int foo(void) { return 42; }\nint bar(void) { return 42; }\nint main(void) { return 0; }\n",
    );
    for lld in [false, true] {
        let program = t.path("icf.out");
        output_ok(
            personality_driver(&t, "gcc", lld).arg("-Wl,--icf=all").arg(&object).arg("-o").arg(&program),
            "gcc --icf=all",
        );
        let library = t.path("icf.so");
        checked(
            Command::new(personality_linker(&t, lld))
                .args(["-shared", "--icf=all"])
                .arg(&object)
                .arg("-o")
                .arg(&library),
        );
        for image in [&program, &library] {
            let listing = readelf_ok(&["-sW"], image);
            let symtab = listing.split("Symbol table '.symtab'").nth(1).unwrap_or_default();
            let value = |name: &str| {
                symtab
                    .lines()
                    .find(|line| line.split_whitespace().nth(7) == Some(name))
                    .and_then(|line| line.split_whitespace().nth(1).map(str::to_owned))
            };
            let (foo, bar) = (value("foo"), value("bar"));
            assert!(foo.is_some() && foo == bar, "lld={lld} {}: foo {foo:?}, bar {bar:?}", image.display());
        }
    }
}

/// Mold #1103: `--gdb-index` built from GCC's `.debug_gnu_pubtypes` omits
/// nested types such as `Outer::Inner` (GCC does not list them there), so gdb
/// shows `<incomplete type>`; `gdb-add-index`, which reads `.debug_info`,
/// lists them. gold and LLD share the omission, so no reference linker is
/// right here.
#[test]
fn mold_1103_gdb_index_lists_nested_types() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "foo.hpp",
        "class Outer {\npublic:\n  class Inner {\n  public:\n    virtual ~Inner();\n    int x;\n  };\n  Inner* impl;\n  Outer();\n};\n",
    );
    let foo = compile_with(
        &t,
        "g++",
        &["-g", "-O0", "-ggnu-pubnames", "-fPIC"],
        "foo.cpp",
        "#include \"foo.hpp\"\nOuter::Outer() { impl = new Inner(); }\nOuter::Inner::~Inner() {}\n",
    );
    for lld in [false, true] {
        let library = t.path("libfoo.so");
        output_ok(
            personality_driver(&t, "g++", lld).args(["-shared", "-Wl,--gdb-index"]).arg(&foo).arg("-o").arg(&library),
            "g++ -shared --gdb-index",
        );
        let index = readelf_ok(&["--debug-dump=gdb_index"], &library);
        assert!(index.contains("Outer::Inner: 0 [global, type]"), "lld={lld}: {index}");
    }
    // End to end: with the index, gdb finds the nested type's definition.
    if Command::new("gdb").arg("--version").output().is_err() {
        return;
    }
    let main = compile_with(
        &t,
        "g++",
        &["-g", "-O0", "-ggnu-pubnames", "-fPIC"],
        "main.cpp",
        "#include \"foo.hpp\"\nint main() {\n    Outer o;\n    return o.impl->x + 1;\n}\n",
    );
    let exe = t.path("main");
    output_ok(
        personality_driver(&t, "g++", true)
            .arg(&main)
            .arg(format!("-L{}", t.dir.path().display()))
            .args(["-lfoo", "-Wl,-rpath,$ORIGIN", "-Wl,--gdb-index", "-o"])
            .arg(&exe),
        "g++ main",
    );
    let gdb = Command::new("gdb")
        .args(["--nh", "-batch", "-ex", "break main", "-ex", "run", "-ex", "ptype o.impl"])
        .arg(&exe)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&gdb.stdout);
    // Some sandboxes forbid ptrace; judge the type only once gdb stopped.
    if stdout.contains("Breakpoint 1, main") {
        assert!(stdout.contains("int x;") && !stdout.contains("incomplete type"), "{stdout}");
    }
}
