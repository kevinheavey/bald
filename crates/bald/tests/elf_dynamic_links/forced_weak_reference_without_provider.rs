//! `-u` is a reference of its own (GNU ld PR 32816, fixed after 2.44): an
//! `--as-needed` library that alone defines the name is needed, so an
//! object's weak reference made strong by `-u` binds to it, and `-u` with
//! no object reference still keeps the library. GNU ld 2.44 dropped the
//! library and reported the strong reference undefined instead.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gnu_ld;

#[test]
fn a_forced_reference_keeps_the_as_needed_library_that_defines_it() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && gnu_ld().is_file(),
        "skipping: needs an x86-64 Linux ELF host and GNU ld"
    );
    let t = AsmLinks::new();
    t.dso(&gnu_ld(), "libqux", ".text\n.globl qux\n.type qux,@function\nqux: ret\n");
    let weak = t.obj("weak", ".weak qux\n.text\n.globl g\ng: call qux@PLT\nret\n");
    let none = t.obj("none", ".text\n.globl h\nh: ret\n");
    for linker in [t.bald("ld.bfd"), t.bald("ld.lld")] {
        for object in [&weak, &none] {
            let args = ["-shared", "-z", "defs", object, "-u", "qux", "--as-needed", "./libqux.so"];
            t.link_ok(&linker, &args);
            assert!(t.readelf("-dW").contains("libqux.so"), "{linker:?} {object}");
        }
    }
}
