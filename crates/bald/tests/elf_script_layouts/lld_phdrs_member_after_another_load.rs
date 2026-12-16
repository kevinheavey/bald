//! In LLD mode a declared LOAD's later member is placed at its load-address
//! offset from the segment's first member, which can fall before a section
//! of another LOAD that was placed in between. The image still ends after
//! the furthest section, not after the last one placed.

use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn lld_phdrs_member_placed_back_in_its_segment_keeps_later_sections_in_the_image() {
    let t = AsmLinks::new();
    let object = t.obj(
        "s",
        ".globl f\nf: call ext@PLT\nret\n.section .tdata,\"awT\",@progbits\n.long 1\n",
    );
    t.write(
        "t.ld",
        "PHDRS { text PT_LOAD; data PT_LOAD; tls PT_TLS; }\n\
         SECTIONS {\n\
           .a 0x400000 : { BYTE(0) } :text\n\
           .tdata 0x2000000 : { *(.tdata) } :data :tls\n\
           .c 0x400100 : { BYTE(0) } :text\n\
         }\n",
    );
    let script = t.path("t.ld");
    t.link_ok(&t.bald("ld.lld"), &["-shared", "-T", script.to_str().unwrap(), &object]);
    let length = std::fs::metadata(t.path("out")).unwrap().len();
    let sections = t.readelf("-SW");
    for line in sections.lines().filter(|line| line.contains("] .")) {
        let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
        if fields[1] == "NOBITS" {
            continue;
        }
        let offset = u64::from_str_radix(fields[3], 16).unwrap();
        let size = u64::from_str_radix(fields[4], 16).unwrap();
        assert!(offset + size <= length, "{line} ends past the {length}-byte file:\n{sections}");
    }
}
