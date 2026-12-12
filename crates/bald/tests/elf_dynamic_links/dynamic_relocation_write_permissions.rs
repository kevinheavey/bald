#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::write_fixture;
use std::path::Path;
use std::process::Command;

#[test]
fn dynamic_relocations_use_the_output_sections_write_permission() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.obj(
        "merged.s",
        ".text\n.globl get\n.type get,@function\n\
         get: mov ptr(%rip),%rax\n mov (%rax),%eax\n ret\n\
         .section .rodata,\"a\",@progbits\nptr: .quad value\n\
         .data\nvalue: .long 42\n.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let script =
        write_fixture(t.path("merged.ld"), "SECTIONS { .merged : { *(.rodata) *(.data) } } INSERT AFTER .text;");
    let loader = t.path("loader");
    let source = write_fixture(
        t.path("loader.c"),
        "#include <dlfcn.h>\nint main(int c, char **v) {\n\
         void *h = dlopen(v[1], RTLD_NOW); if (!h) return 1;\n\
         int (*get)(void) = dlsym(h, \"get\"); return !get || get() != 42; }\n",
    );
    output_ok(Command::new("cc").arg(&source).args(["-ldl", "-o"]).arg(&loader), "compile loader");
    for linker in [Path::new("ld").to_path_buf(), bald_bfd_executable()] {
        for threads in ["--threads=1", "--threads=4"] {
            for text in ["text", "notext"] {
                let library = t.path("merged.so");
                let mut command = Command::new(&linker);
                command.env("BALD_CACHE", "0").arg("-shared");
                if linker == bald_bfd_executable() {
                    command.args(["--no-fork", threads]);
                }
                output_ok(
                    command.args(["-z", text, "-T"]).arg(&script).arg(&object).arg("-o").arg(&library),
                    "link writable output containing read-only input relocations",
                );
                let dynamic = readelf_stdout(&["-dW"], &library);
                assert!(!dynamic.contains("TEXTREL"), "{dynamic}");
                output_ok(Command::new(&loader).arg(&library), "run relocated merged output");
            }
        }
    }
    // Without the writable merge, this really is a text relocation.
    let output = Command::new(bald_bfd_executable())
        .env("BALD_CACHE", "0")
        .args(["--no-fork", "-shared", "-z", "text"])
        .arg(&object)
        .arg("-o")
        .arg(t.path("readonly.so"))
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("read-only section"));
}
