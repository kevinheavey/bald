//! Reproducers from open Mold linker issues (github.com/rui314/mold), run
//! against Bald to check that it does not share the bug. Each test names the
//! issue it comes from.

use super::*;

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
