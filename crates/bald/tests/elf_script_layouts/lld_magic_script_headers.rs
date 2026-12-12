#![cfg(target_os = "linux")]
//! LLD reserves header slots for a PT_PHDR and a header LOAD it later
//! drops only in demand-paged output. Under `-N`/`-n` with a SECTIONS
//! script bald's LLD personality reserved those two slots anyway, so
//! SIZEOF_HEADERS was 0x70 bytes too large.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::write_fixture;

#[test]
fn magic_outputs_reserve_no_dropped_header_slots() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.compile(
        "t.s",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let script = write_fixture(
        t.path("t.lds"),
        "SECTIONS {\n  .text 0x100000 : { *(.text) }\n  .data : { *(.data) }\n  hdr = SIZEOF_HEADERS;\n}\n",
    );
    for (magic, expected) in [("-N", 0xb0u64), ("-n", 0xe8), ("-z", 0x158)] {
        let mut args = vec!["-flavor", "ld.lld", "-T", script.to_str().unwrap()];
        if magic == "-z" {
            args.extend(["-z", "max-page-size=4096"]);
        } else {
            args.push(magic);
        }
        let exe = t.link_ok(&args);
        let symbols = readelf_stdout(&["-sW"], &exe);
        let line = symbols.lines().find(|line| line.ends_with(" hdr")).unwrap();
        assert_eq!(u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap(), expected, "{magic}");
    }
}
