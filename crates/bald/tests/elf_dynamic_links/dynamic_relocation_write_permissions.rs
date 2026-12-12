#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::path::Path;
use std::process::Command;

#[test]
fn dynamic_relocations_use_the_output_sections_write_permission() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object(
        "merged.s",
        ".text\n.globl get\n.type get,@function\n\
         get: mov ptr(%rip),%rax\n mov (%rax),%eax\n ret\n\
         .section .rodata,\"a\",@progbits\nptr: .quad value\n\
         .data\nvalue: .long 42\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let script = t.write("merged.ld", "SECTIONS { .merged : { *(.rodata) *(.data) } } INSERT AFTER .text;");
    let loader = t.path("loader");
    let source = t.write(
        "loader.c",
        "#include <dlfcn.h>\nint main(int c, char **v) {\n\
         void *h = dlopen(v[1], RTLD_NOW); if (!h) return 1;\n\
         int (*get)(void) = dlsym(h, \"get\"); return !get || get() != 42; }\n",
    );
    Command::new("cc").arg(&source).args(["-ldl", "-o"]).arg(&loader).checked_as("compile loader");
    for linker in [Path::new("ld").to_path_buf(), bald_bfd_executable()] {
        for threads in ["--threads=1", "--threads=4"] {
            for text in ["text", "notext"] {
                let library = t.path("merged.so");
                let mut command = Command::new(&linker);
                command.env("BALD_CACHE", "0").arg("-shared");
                if linker == bald_bfd_executable() {
                    command.args(["--no-fork", threads]);
                }
                command
                    .args(["-z", text, "-T"])
                    .arg(&script)
                    .input_output(&object, &library)
                    .checked_as("link writable output containing read-only input relocations");
                let dynamic = readelf_stdout(&["-dW"], &library);
                assert!(!dynamic.contains("TEXTREL"), "{dynamic}");
                Command::new(&loader).arg(&library).checked_as("run relocated merged output");
            }
        }
    }
    // Without the writable merge, this really is a text relocation.
    let output = uncached(bald_bfd_executable())
        .args(["--no-fork", "-shared", "-z", "text"])
        .input_output(&object, t.path("readonly.so"))
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("read-only section"));
}
