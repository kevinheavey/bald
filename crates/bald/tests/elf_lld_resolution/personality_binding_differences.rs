#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

#[test]
fn merge_and_common_gc_follow_personality() {
    let mut t = TestDir::new();
    let object = t.obj("gc.s", ".text\n.globl _start\n_start: lea used(%rip),%rax; mov common_used(%rip),%eax; ret\n.comm common_used,8,8\n.comm common_dead,8,8\n.section .rodata.str1.1,\"aMS\",@progbits,1\nused: .string \"used\"\n.globl version_stamp\nversion_stamp: .string \"dead-stamp\"\n", &[]);
    for lld in [false, true] {
        let image = t.path(if lld { "lld" } else { "gnu" });
        let driver = bald_as(t.dir.path(), if lld { "ld.lld" } else { "ld" });
        let mut command = Command::new(driver);
        command.args(["--no-fork", "--gc-sections"]);
        output_ok(command.arg(&object).arg("-o").arg(&image), "GC personality");
        let symbols = readelf_stdout(&["-Ws"], &image);
        assert!(symbols.contains("common_used"));
        assert_eq!(symbols.contains("common_dead"), !lld);
        // Merge sections are collected whole, as with GNU ld: the live one
        // keeps all its strings, `version_stamp` and its symbol included
        // (clanker-docs/output-order-policy.md; LLD's fragment GC drops them).
        assert!(symbols.contains("version_stamp"));
    }
}

#[test]
fn real_reference_strengthens_weak_original_in_lld() {
    let mut t = TestDir::new();
    let object = t.obj(
        "wrap.s",
        ".text\n.globl _start\n_start: call __real_f; ret\n.weak f\nf: ret\n.globl __wrap_f\n__wrap_f: ret\n",
        &[],
    );
    let image = t.path("wrap");
    let driver = bald_as(t.dir.path(), "ld.lld");
    Command::new(driver)
        .args(["--no-fork", "--wrap=f"])
        .arg(&object)
        .arg("-o")
        .arg(&image)
        .checked_as("wrapped binding");
    let symbols = readelf_stdout(&["-Ws"], &image);
    assert!(symbols.lines().any(|line| line.ends_with(" f") && line.contains("GLOBAL")), "{symbols}");
}

#[test]
fn copied_weak_definition_has_consistent_binding() {
    let mut t = TestDir::new();
    let libobj = t.obj("lib.s", ".data\n.weak w\n.type w,@object\n.size w,8\nw: .quad 7\n", &[]);
    let lib = t.path("lib.so");
    Command::new(bald_bfd_executable()).arg("-shared").arg(&libobj).arg("-o").arg(&lib).checked_as("shared definition");
    let object = t.obj("copy.s", ".globl _start\n_start: mov w(%rip),%eax; ret\n", &[]);
    let image = t.path("copy");
    Command::new(bald_bfd_executable()).arg(&object).arg(&lib).arg("-o").arg(&image).checked_as("copy binding");
    let symbols = readelf_stdout(&["-Ws"], &image);
    let entries: Vec<_> = symbols.lines().filter(|line| line.ends_with(" w")).collect();
    assert_eq!(entries.len(), 2, "{symbols}");
    assert!(entries.iter().all(|line| line.contains("WEAK")), "{symbols}");
}

#[test]
fn unmatched_script_name_still_interposes_versioned_library() {
    let mut t = TestDir::new();
    let libobj = t.obj("version.s", ".text\n.globl f\n.type f,@function\nf: ret\n", &[]);
    let script = write_fixture(t.path("lib.ver"), "V2 { global: *; };");
    let lib = t.path("version.so");
    Command::new(bald_bfd_executable())
        .arg("-shared")
        .arg(&libobj)
        .arg("--version-script")
        .arg(&script)
        .arg("-o")
        .arg(&lib)
        .checked_as("versioned library");
    let object = t.obj("interpose.s", ".text\n.globl _start,f\n.type f,@function\n_start: ret\nf: ret\n", &[]);
    for text in ["{ local: zzz; };", "{ global: _start; };", "VX { global: _start; };"] {
        std::fs::write(&script, text).unwrap();
        let image = t.path("interpose");
        Command::new(bald_bfd_executable())
            .arg(&object)
            .arg(&lib)
            .arg("--version-script")
            .arg(&script)
            .arg("-o")
            .arg(&image)
            .checked_as("unmatched version");
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &image);
        assert!(symbols.lines().any(|line| line.ends_with(" f")), "{text}: {symbols}");
    }
}

#[test]
fn tls_module_base_is_local_and_personality_places_it() {
    let mut t = TestDir::new();
    let object = t.obj("tls.s", ".text\n.globl get\nget: lea _TLS_MODULE_BASE_@TLSDESC(%rip),%rax; call *_TLS_MODULE_BASE_@TLSCALL(%rax); ret\n.section .tdata,\"awT\",@progbits\n.long 5\n", &[]);
    for lld in [false, true] {
        let driver = bald_as(t.dir.path(), if lld { "ld.lld" } else { "ld" });
        let image = t.path("tls.so");
        Command::new(driver).arg("-shared").arg(&object).arg("-o").arg(&image).checked_as("TLS base");
        let symbols = readelf_stdout(&["-Ws"], &image);
        let line = symbols.lines().find(|line| line.ends_with(" _TLS_MODULE_BASE_")).unwrap();
        assert!(line.contains("LOCAL"), "{line}");
        assert_eq!(line.contains("ABS"), lld, "{line}");
    }
}

#[test]
fn mingw_lld_output_def_uses_lld_format() {
    let t = TestDir::new();
    let source = t.path("exports.s");
    let object = t.path("exports.obj");
    std::fs::write(&source, ".text\n.globl DllMainCRTStartup,f,g\nDllMainCRTStartup: ret\nf: ret\ng: ret\n").unwrap();
    Command::new("clang")
        .args(["--target=x86_64-w64-windows-gnu", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .checked_as("COFF assembly");
    let definition = write_fixture(t.path("input.def"), "EXPORTS\n f @5 NONAME\n g PRIVATE\n fw=kernel32.Sleep\n");
    let driver = bald_as(t.dir.path(), "ld.lld");
    let generated = t.path("output.def");
    Command::new(driver)
        .args(["-m", "i386pep", "--shared"])
        .arg(&object)
        .arg(&definition)
        .arg("--output-def")
        .arg(&generated)
        .arg("-o")
        .arg(t.path("exports.dll"))
        .checked_as("MinGW definition output");
    let text = std::fs::read_to_string(generated).unwrap();
    assert!(text.starts_with("EXPORTS"), "{text}");
    for forbidden in ["LIBRARY", "NONAME", "PRIVATE", "kernel32"] {
        assert!(!text.contains(forbidden), "{text}");
    }
}

#[test]
fn security_metadata_alone_does_not_create_live_import_thunk() {
    let t = TestDir::new();
    let source = t.path("security.s");
    let object = t.path("security.obj");
    std::fs::write(
        &source,
        ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n.section .gfids$y,\"dr\"\n.symidx Imported\n",
    )
    .unwrap();
    Command::new("clang")
        .args(["--target=x86_64-pc-windows-msvc", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .checked_as("CFG assembly");
    let definition = t.path("imports.def");
    let library = t.path("imports.lib");
    std::fs::write(&definition, "LIBRARY test.dll\nEXPORTS\nImported\n").unwrap();
    Command::new("llvm-dlltool")
        .args(["-m", "i386:x86-64", "-d"])
        .arg(&definition)
        .arg("-l")
        .arg(&library)
        .checked_as("import library");
    for gc in [false, true] {
        let image = t.path("security.exe");
        Command::new(bald_bfd_executable())
            .args(["-flavor", "lld-link", "/entry:mainCRTStartup", "/subsystem:console", "/guard:cf"])
            .arg(if gc { "/opt:ref" } else { "/opt:noref" })
            .arg(&object)
            .arg(&library)
            .arg(format!("/out:{}", image.display()))
            .checked_as("metadata imports");
        let output = Command::new("llvm-objdump").arg("-d").arg(&image).checked_as("thunk disassembly");
        let text = String::from_utf8_lossy(&output.stdout);
        assert_eq!(text.contains("jmp"), !gc, "{text}");
    }
}
