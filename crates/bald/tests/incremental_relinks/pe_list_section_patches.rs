#![cfg(target_os = "linux")]
use crate::support::{check_pe_patch, compile_pe};
use bald_test_support_base::elf_tools::available;

#[test]
fn pe_patch_removing_a_linker_set_entry_leaves_no_null_slot() {
    bald_test_support_host_tools::skip_unless!(
        available("clang") && available("wine"),
        "skipping: clang or wine not available"
    );
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    std::fs::write(dir.join("crt.c"), "int main(void);\nint mainCRTStartup(void) { return main(); }\n").unwrap();
    std::fs::write(
        dir.join("tab.c"),
        "typedef int (*entry)(void);\n#pragma section(\"plug$a\", read)\n#pragma section(\"plug$z\", read)\n\
         __declspec(allocate(\"plug$a\")) const entry plug_a = 0;\n\
         __declspec(allocate(\"plug$z\")) const entry plug_z = 0;\n\
         int run_plugins(void) {\n  int sum = 0;\n  for (const entry *p = &plug_a + 1; p < &plug_z; p++) sum += (*p)();\n\
           return (int)(&plug_z - &plug_a - 1) * 10 + sum;\n}\n",
    )
    .unwrap();
    let entry = |name: &str, value: u32| {
        format!(
            "typedef int (*entry)(void);\n#pragma section(\"plug$m\", read)\n\
             static int {name}(void) {{ return {value}; }}\n\
             __declspec(allocate(\"plug$m\")) __attribute__((used)) static const entry {name}_entry = {name};\n"
        )
    };
    std::fs::write(
        dir.join("main.c"),
        entry("main_plugin", 1) + "int run_plugins(void);\nint main(void) { return run_plugins(); }\n",
    )
    .unwrap();
    compile_pe(dir, "crt.c", "crt.o");
    compile_pe(dir, "tab.c", "tab.o");
    compile_pe(dir, "main.c", "main.o");
    std::fs::write(dir.join("u1.c"), entry("u1_plugin", 4) + "int u1_value = 3;\n").unwrap();
    compile_pe(dir, "u1.c", "v1.o");
    std::fs::write(dir.join("u1.c"), "int u1_value = 3;\n").unwrap();
    compile_pe(dir, "u1.c", "v2.o");
    check_pe_patch(
        dir,
        &["crt.o", "tab.o", "u1.o", "main.o"],
        25,
        11,
        "removing a table entry",
        "patched linker set keeps the removed entry's slot",
    );
}
