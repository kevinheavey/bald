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
