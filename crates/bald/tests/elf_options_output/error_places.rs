#![cfg(target_os = "linux")]
//! Errors name the input, and where they can the section, function and
//! source line, that is at fault.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use bald_test_support_dynamic::elf_dynamic::clang_llvmgold_available;

/// Compile `source` as `name.c` to `name.o` in the test's directory.
fn compile(t: &TestDir, compiler: &str, name: &str, source: &str, flags: &[&str]) {
    let input = format!("{name}.c");
    t.write(&input, source);
    let output = format!("{name}.o");
    command_in(compiler, t.dir.path()).args(flags).args(["-c", &input, "-o", &output]).checked_as("compile");
}

/// What a link that must fail prints.
fn refused(t: &TestDir, flavor: &str, args: &[&str]) -> String {
    let command = ["-flavor", flavor, "-o", "out"];
    let output = uncached_in(bald_bfd_executable(), t.dir.path()).args(command).args(args).output().unwrap();
    assert!(!output.status.success(), "{flavor} {args:?} should fail");
    String::from_utf8(output.stderr).unwrap()
}

#[test]
fn a_damaged_shared_library_is_named() {
    let Some(t) = TestDir::x86_64() else { return };
    compile(&t, "cc", "start", "void _start(void) {}\n", &[]);
    compile(&t, "cc", "library", "int f(void) { return 1; }\n", &["-fPIC"]);
    command_in("cc", t.dir.path()).args(["-shared", "-nostdlib", "library.o", "-o", "lib.so"]).checked_as("link");
    let mut bytes = std::fs::read(t.path("lib.so")).unwrap();
    bytes[32..40].copy_from_slice(&0xffff_ffff_u64.to_le_bytes());
    std::fs::write(t.path("lib.so"), bytes).unwrap();
    for flavor in ["ld.lld", "ld.bfd"] {
        let stderr = refused(&t, flavor, &["start.o", "lib.so"]);
        assert!(stderr.contains("lib.so: program headers out of bounds"), "{flavor}: {stderr}");
    }
}

#[test]
fn damaged_bitcode_is_named() {
    let Some(t) = TestDir::x86_64() else { return };
    if !clang_llvmgold_available() {
        eprintln!("skipping: clang + LLVMgold.so not available");
        return;
    }
    compile(&t, "clang", "start", "void _start(void) {}\n", &["-flto"]);
    compile(&t, "clang", "damaged", "int f(void) { return 1; }\n", &["-flto"]);
    let bytes = std::fs::read(t.path("damaged.o")).unwrap();
    // Cut in a block, which bald reads, and in the header, which the plugin
    // refuses without a file name.
    for length in [bytes.len() / 2, 8] {
        std::fs::write(t.path("damaged.o"), &bytes[..length]).unwrap();
        for flavor in ["ld.lld", "ld.bfd"] {
            let stderr = refused(&t, flavor, &["start.o", "damaged.o"]);
            assert!(stderr.contains("damaged.o: "), "{flavor} {length}: {stderr}");
        }
    }
}

/// Only one input need disagree with `-m`: it is the one to name.
#[test]
fn an_input_the_emulation_rules_out_is_named() {
    let Some(t) = TestDir::x86_64() else { return };
    compile(&t, "cc", "start", "void _start(void) {}\n", &[]);
    for flavor in ["ld.lld", "ld.bfd"] {
        let stderr = refused(&t, flavor, &["-m", "elf_i386", "start.o"]);
        assert!(stderr.contains("the -m emulation names X86, but start.o is X86_64"), "{stderr}");
    }
}
