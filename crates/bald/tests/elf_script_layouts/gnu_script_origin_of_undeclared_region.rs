#![cfg(target_os = "linux")]
//! GNU ld adds a region an expression names in `ORIGIN()`/`LENGTH()`
//! without declaring it, and then requires one for every loadable section
//! (catching a misspelled region name).
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::write_fixture;

#[test]
fn reading_an_undeclared_region_requires_regions() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.compile("a.s", ".globl _start\n.text\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n", &[]);
    for (script, fails) in [
        ("SECTIONS { . = 0x400000; .text : { *(.text) } } x = ORIGIN(flash);", true),
        ("SECTIONS { . = 0x400000; .text : { *(.text) } } x = LENGTH(flash);", true),
        (
            "MEMORY { flash : ORIGIN = 0x400000, LENGTH = 1M }\nSECTIONS { .text : { *(.text) } > flash } x = ORIGIN(flash);",
            false,
        ),
    ] {
        let path = write_fixture(t.path("link.t"), script);
        let (_, output) = t.link(&["-flavor", "ld.bfd", "-static", "-T", path.to_str().unwrap()]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(!output.status.success(), fails, "{script}: {stderr}");
        if fails {
            assert!(stderr.contains("no memory region specified for loadable section"), "{stderr}");
        }
    }
}
