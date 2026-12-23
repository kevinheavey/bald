//! The first object of an image to have DWARF sections, which a patch does
//! not write: the image must have them as a full link's would.

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, readobj, stderr};

const TRIPLE: &str = "x86_64-w64-windows-gnu";

#[test]
fn an_object_gaining_the_first_dwarf_puts_it_in_the_image() {
    let Some(t) = P::with_tools() else { return };
    let entry = t.assemble("entry.s", TRIPLE, ".text\n.globl entry\nentry: call edited\nret\n");
    let plain = ".text\n.globl edited\nedited: ret\n";
    let debug = format!("{plain}nop\n.section .debug_info,\"dr\"\n.long 0x1111\n");
    for (flavor, kept, flags) in [
        ("ld.bfd", true, &["-m", "i386pep", "-e", "entry", "-o", "t.exe"][..]),
        ("ld.lld", true, &["-m", "i386pep", "-e", "entry", "-o", "t.exe"]),
        ("ld.bfd", false, &["-m", "i386pep", "-e", "entry", "-S", "-o", "t.exe"]),
        ("lld-link", true, &["/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug:dwarf", "/out:t.exe"]),
    ] {
        let cache = t.path(&format!("cache-{flavor}-{kept}"));
        for (source, expected) in [(plain, false), (&debug, kept)] {
            let edited = t.assemble("edited.s", TRIPLE, source);
            let output = command_in(bald_executable(), t.path(""))
                .args(["-flavor", flavor, "--no-fork", "--stats", "--incremental"])
                .args(flags)
                .args([&entry, &edited])
                .env("BALD_CACHE", &cache)
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", stderr(&output));
            assert_eq!(
                readobj(&["--sections"], &t.path("t.exe")).contains(".debug_info"),
                expected,
                "{flavor}: {}",
                stderr(&output)
            );
            // Without it in the image, the object is still patched.
            assert!(kept || source == plain || stderr(&output).contains("patch-link"), "{}", stderr(&output));
        }
    }
}
