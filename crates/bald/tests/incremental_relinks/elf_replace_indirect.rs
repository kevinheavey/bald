#![cfg(target_os = "linux")]
//! Edits of objects that call the image's indirect functions, as nearly
//! every object of a static glibc program does (`strlen`, `memcpy`).
use crate::elf_replace_discarded::{Session, patched};
use crate::support::gnu_dir;
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;

/// A call goes through the slot startup fills, so an edit that makes one is
/// patched, whether or not the object made it before. The address of such a
/// function must be the same everywhere, so an edit that takes it links in
/// full.
#[test]
fn a_call_of_an_indirect_function_is_patched() {
    skip_unless!(cfg!(target_env = "gnu") && available("gcc"), "skipping: no gcc for glibc");
    for mode in [&["-static", "-fno-pie", "-no-pie"][..], &["-static-pie", "-fPIE"], &["-fPIE", "-pie"]] {
        let temp = gnu_dir();
        let dir = temp.path();
        let flags = [mode, &["-fno-builtin", "-ffunction-sections", "-Wl,--gc-sections"]].concat();
        std::fs::write(
            dir.join("pick.c"),
            "static int one(int x) { return x + 1; }\nstatic int (*pick(void))(int) { return one; }\n\
             __attribute__((visibility(\"hidden\"), ifunc(\"pick\"))) int chosen(int);\n\
             int through(int x) { return chosen(x) * 10; }\n",
        )
        .unwrap();
        let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "pick.o"] };
        session.run("0", &[&["-O1", "-c", "pick.c"][..], &flags].concat());
        let main = |value: &str| {
            format!(
                "#include <stdio.h>\n#include <string.h>\nint through(int);\n\
                 __attribute__((visibility(\"hidden\"))) int chosen(int);\n\
                 const char *volatile text = \"four\";\n\
                 int main(void) {{ int n = (int)strlen(text); printf(\"%d %d\\n\", n, {value}); return 0; }}\n"
            )
        };
        session.step("main.c", &main("through(1)"), "4 20\n");
        patched(&session.step("main.c", &main("through(1) + 2"), "4 22\n"));
        patched(&session.step("main.c", &main("through(1) + chosen(4)"), "4 25\n"));
        patched(&session.step("main.c", &main("chosen(n) + through(2) + chosen(6)"), "4 42\n"));
        let taken = "({ int (*volatile f)(int) = chosen; f(7) + chosen(1); })";
        let stats = session.step("main.c", &main(taken), "4 10\n");
        assert!(stats.contains("indirect function needs a full link"), "{stats}");
    }
}
