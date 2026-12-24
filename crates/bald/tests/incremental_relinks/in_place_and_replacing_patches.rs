#![cfg(target_os = "linux")]
use crate::support::{check_pe_patch, compile_pe};
use bald_test_support_base::elf_tools::available;

/// The re-placing patch's output must match a full link in behaviour. Here an
/// edit turns `u1_base = 5` into `u1_base = compute(5)`: `u1.o` gains its first
/// dynamic initializer (`.CRT$XCU`), and `main.o`'s existing initializer reads
/// `u1_base`.
#[test]
fn pe_new_initializer_runs_in_its_objects_place_after_a_patch() {
    bald_test_support_host_tools::skip_unless!(
        available("clang") && available("wine"),
        "skipping: clang or wine not available"
    );
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    std::fs::write(
        dir.join("crt.c"),
        "typedef void (*pfn)(void);\n#pragma section(\".CRT$XCA\", long, read)\n\
         #pragma section(\".CRT$XCZ\", long, read)\n\
         __declspec(allocate(\".CRT$XCA\")) const pfn __xc_a[] = {0};\n\
         __declspec(allocate(\".CRT$XCZ\")) const pfn __xc_z[] = {0};\nint main(void);\n\
         int mainCRTStartup(void) {\n  for (const pfn *p = __xc_a; p < __xc_z; p++)\n    if (*p) (*p)();\n  return main();\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("main.cpp"),
        "extern \"C\" int u1_base;\nstruct Seen { int value; Seen() : value(u1_base) {} };\n\
         static Seen seen;\nint main() { return seen.value; }\n",
    )
    .unwrap();
    compile_pe(dir, "crt.c", "crt.o");
    compile_pe(dir, "main.cpp", "main.o");
    let edit = |text: &str, object: &str| {
        std::fs::write(dir.join("u1.cpp"), text).unwrap();
        compile_pe(dir, "u1.cpp", object);
    };
    edit("extern \"C\" int u1_base = 5;\n", "v1.o");
    edit(
        "static int compute(int v) { volatile int k = v; return k * 3; }\nextern \"C\" int u1_base = compute(5);\n",
        "v2.o",
    );
    check_pe_patch(
        dir,
        &["crt.o", "u1.o", "main.o"],
        5,
        15,
        "initializer edit",
        "patched output runs initializers out of input order",
    );
}

/// Data right before a function (GHC's info tables) is read through its
/// address, here by an object the edit leaves alone. The jump a patch left at
/// that address had `int3` before it.
#[test]
fn pe_data_before_a_grown_function_stays_readable_through_its_address() {
    bald_test_support_host_tools::skip_unless!(
        available("clang") && available("wine"),
        "skipping: clang or wine not available"
    );
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    std::fs::write(
        dir.join("main.c"),
        "int f1(int), f2(int);\nint (*volatile table[2])(int) = { f1, f2 };\n\
         int mainCRTStartup(void) { return ((int *)table[0])[-2] + ((int *)table[1])[-2] + table[1](1); }\n",
    )
    .unwrap();
    compile_pe(dir, "main.c", "main.o");
    for (object, body, tag) in [("v1.o", 1, 10), ("v2.o", 200, 20)] {
        let mut text = String::from("__asm__(\".text\\n\"\n");
        for k in 1..=2 {
            text += &format!(
                "\".p2align 3\\n.quad {tag}\\n.globl f{k}\\n.def f{k}; .scl 2; .type 32; .endef\\nf{k}:\\n\
                 .rept {body}\\nnopl 0(%rax,%rax)\\n.endr\\nleal {k}(%rcx), %eax\\nret\\n\"\n"
            );
        }
        std::fs::write(dir.join("u1.c"), text + ");\n").unwrap();
        compile_pe(dir, "u1.c", object);
    }
    check_pe_patch(dir, &["main.o", "u1.o"], 23, 43, "a grown function", "the data before a function is lost");
}
