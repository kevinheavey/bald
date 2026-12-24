//! In LLD mode a declared LOAD's later member is placed at its load-address
//! offset from the segment's first member, which can fall before a section
//! of another LOAD that was placed in between. The image still ends after
//! the furthest section, not after the last one placed.

use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn lld_phdrs_member_placed_back_in_its_segment_keeps_later_sections_in_the_image() {
    let t = AsmLinks::new();
    let object = t.obj("s", ".globl f\nf: call ext@PLT\nret\n.section .tdata,\"awT\",@progbits\n.long 1\n");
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

/// A section in no segment (`:NONE`) that a LOAD goes on behind is mapped by
/// that LOAD, so its bytes sit at its distance into it. Space the LOAD's
/// first section only reserves takes no file bytes, and the section went to
/// the LOAD's start, over the reserved space.
#[test]
fn lld_section_outside_the_segment_that_spans_it_keeps_its_place_in_the_file() {
    let t = AsmLinks::new();
    let object = t.obj(
        "s",
        ".globl _start\n_start: ret\n.data\n.quad 0xd1d1\n.section .r,\"aw\",@nobits\n.zero 48\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for reserved in [". += 0x30;", "*(.r)"] {
        t.write(
            "t.ld",
            &format!(
                "PHDRS {{ data PT_LOAD FLAGS(7); }}\n\
                 SECTIONS {{ . = 0x10000; .res : {{ {reserved} }} :data .got : {{ x = .; }} :NONE\n\
                   .data : {{ *(.data) }} :NONE .text : {{ *(.text) }} :data }}\n"
            ),
        );
        t.link_ok(&t.bald("ld.lld"), &["-T", "t.ld", &object]);
        let hex = |field: &str| usize::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
        let segments = t.readelf("-lW");
        let load = segments.lines().find(|line| line.trim_start().starts_with("LOAD ")).unwrap();
        let load: Vec<_> = load.split_whitespace().collect();
        let sections = t.readelf("-SW");
        let data = sections.lines().find(|line| line.contains("] .data ")).unwrap();
        let data: Vec<_> = data.split_once("] ").unwrap().1.split_whitespace().collect();
        let (address, offset) = (hex(data[2]), hex(data[3]));
        assert_eq!(offset - hex(load[1]), address - hex(load[2]), "{reserved}:\n{sections}\n{segments}");
        assert_eq!(std::fs::read(t.path("out")).unwrap()[offset..][..2], [0xd1, 0xd1]);
    }
}
