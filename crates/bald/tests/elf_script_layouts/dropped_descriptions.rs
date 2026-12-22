//! An output description that ends up holding nothing leaves no trace: not
//! in the segments around it, not in the load address of the next section
//! and not in the location counter. Except where noted, the expected values
//! are GNU ld 2.44's and ld.lld 23's.

use bald_test_support_host_tools::asm_links::AsmLinks;

const OBJECT: &str = ".globl _start\n.text\n_start: ret\n.zero 28\n\
    .section .r,\"a\"\n.quad 2\n.section .d,\"aw\"\n.balign 32\n.quad 1\n\
    .section .d2,\"aw\"\n.quad 3\n.section .b,\"aw\",@nobits\n.zero 9\n";

fn linked(driver: &str, script: &str, flags: &[&str]) -> AsmLinks {
    let t = AsmLinks::new();
    let object = t.obj("o", OBJECT);
    t.write("t.ld", script);
    let path = t.path("t.ld");
    let mut args = vec!["-T", path.to_str().unwrap(), &object];
    args.extend(flags);
    t.link_ok(&t.bald(driver), &args);
    t
}

fn hex(field: &str) -> u64 {
    u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap()
}

/// (offset, address, load address, file size, memory size) of each LOAD.
fn loads(t: &AsmLinks) -> Vec<[u64; 5]> {
    let headers = t.readelf("-lW");
    headers
        .lines()
        .filter_map(|line| line.trim().strip_prefix("LOAD"))
        .map(|line| {
            let fields: Vec<&str> = line.split_whitespace().take(5).collect();
            std::array::from_fn(|i| hex(fields[i]))
        })
        .collect()
}

fn assert_disjoint(t: &AsmLinks) {
    let loads = loads(t);
    for (i, a) in loads.iter().enumerate() {
        for b in &loads[i + 1..] {
            assert!(a[1] + a[4] <= b[1] || b[1] + b[4] <= a[1], "LOADs overlap in memory:\n{}", t.readelf("-SlW"));
        }
    }
}

fn symbol(t: &AsmLinks, name: &str) -> u64 {
    let symbols = t.readelf("-sW");
    let line = symbols.lines().find(|line| line.split_whitespace().last() == Some(name)).unwrap();
    hex(line.split_whitespace().nth(1).unwrap())
}

#[test]
fn gnu_leading_empty_section_does_not_stretch_a_segment_over_another() {
    // `.out1` loads through `rom`, so it sorts ahead of `.data`, whose LOAD
    // would otherwise start below it and lay its zeros over it. GNU ld 2.44
    // does emit that overlap here, which no loader can want.
    let t = linked(
        "ld.bfd",
        "MEMORY {\n  rom (rx) : ORIGIN = 0x400000, LENGTH = 256K\n  ram2 (w!x) : ORIGIN = 0xa00000, LENGTH = 256K\n}\n\
         SECTIONS {\n  .text : { *(.text) } > rom\n  .data : { . = .; } > ram2\n  .out1 : { *(.d) } > ram2 AT> rom\n\
           .bss : { . = ALIGN(16); *(.b) } > ram2 AT> ram2\n  .rest : { *(.d2) } > ram2 AT> rom\n  .ro : { *(.r) } > rom\n}\n",
        &[],
    );
    assert_disjoint(&t);
}

#[test]
fn lld_description_with_only_a_fill_does_not_extend_the_previous_segment() {
    for flags in [&["-n"][..], &[][..]] {
        let t = linked(
            "ld.lld",
            "SECTIONS {\n  .out1 : { *(.d) }\n  .out2 : ALIGN(64) { FILL(0x90909090) }\n  .out3 : { *(.d2) }\n}\n",
            flags,
        );
        assert_disjoint(&t);
        assert_eq!(loads(&t).len(), 3, "{}", t.readelf("-SlW"));
    }
}

#[test]
fn gnu_dropped_addressed_description_gives_no_load_address() {
    // The pattern could claim a generated section, but this link makes none.
    for pattern in [".note.gnu.build-id", ".note*", ".dynst*"] {
        let t = linked(
            "ld.bfd",
            &format!(
                "SECTIONS {{\n  .q ALIGN(16) : AT(0x910000) {{ *({pattern}) }}\n  .ro : {{ *(.r) }}\n  .t : {{ *(.text .d .d2 .b) }}\n}}\n"
            ),
            &[],
        );
        for load in loads(&t) {
            assert_eq!(load[1], load[2], "{pattern}:\n{}", t.readelf("-lW"));
        }
    }
}

#[test]
fn unmatched_common_selector_does_not_align_the_location_counter() {
    for driver in ["ld.bfd", "ld.lld"] {
        for selector in ["*(COMMON)", "*(.nothing) *(COMMON)", "*(.nothing)"] {
            let t = linked(
                driver,
                &format!(
                    "SECTIONS {{\n  . = 0x400000;\n  .text : {{ *(.text) }}\n  .bss : ALIGN(64) {{ {selector} }}\n  \
                     end = .;\n  .rest : {{ *(.r .d .d2 .b) }}\n}}\n"
                ),
                &[],
            );
            assert_eq!(symbol(&t, "end"), 0x40001d, "{driver} {selector}");
        }
    }
}

#[test]
fn gnu_counter_stays_after_a_second_dropped_description() {
    // `.heap` is dropped but moved `.`; `.c`, dropped after it, must not take
    // the counter back below `heap`.
    let t = linked(
        "ld.bfd",
        "SECTIONS {\n  . = 0x400000;\n  .text : { *(.text .r .d .d2 .b) }\n  .heap ALIGN(0x1000) : { heap = .; }\n  \
         .c ALIGN(8) : { *(COMMON) }\n  end = .;\n}\n",
        &[],
    );
    assert_eq!((symbol(&t, "heap"), symbol(&t, "end")), (0x401000, 0x401000));
}

#[test]
fn overlay_keeps_its_load_address_when_its_first_member_is_dropped() {
    for lead in ["*(.nothing)", "*(COMMON)", ". = ALIGN(16);"] {
        for driver in ["ld.bfd", "ld.lld"] {
            let t = linked(
                driver,
                &format!(
                    "SECTIONS {{\n  . = 0x400000;\n  .text : {{ *(.text) }}\n  OVERLAY 0x500000 : AT(0x900000) {{\n    \
                     .o1 {{ {lead} }}\n    .o2 {{ *(.d) }}\n    .o3 {{ *(.d2) }}\n  }}\n  .rest : {{ *(.r .b) }}\n}}\n"
                ),
                &["--no-check-sections"],
            );
            let at: Vec<_> = loads(&t).iter().filter(|load| load[1] == 0x500000).map(|load| load[2]).collect();
            assert_eq!(at, [0x900000, 0x900008], "{driver} {lead}:\n{}", t.readelf("-SlW"));
        }
    }
}

#[test]
fn gnu_overlay_with_only_dropped_members_sets_the_next_load_address() {
    for member in ["*(.nothing)", "*(COMMON)", "*(.got)", ". = ALIGN(16);"] {
        let t = linked(
            "ld.bfd",
            &format!(
                "SECTIONS {{\n  . = 0x400000;\n  OVERLAY : AT(0x910000) {{ .o1 {{ {member} }} }}\n  \
                 .rest 0x600000 : {{ *(.text .r .d .d2 .b) }}\n}}\n"
            ),
            &[],
        );
        let at: Vec<_> = loads(&t).iter().map(|load| (load[1], load[2])).collect();
        assert_eq!(at, [(0x600000, 0xb10000)], "{member}:\n{}", t.readelf("-SlW"));
    }
}

#[test]
fn gnu_dropped_overlay_without_at_returns_the_load_address_to_the_counter() {
    for member in ["*(.nothing)", "*(COMMON)", ". = ALIGN(16);"] {
        let t = linked(
            "ld.bfd",
            &format!(
                "SECTIONS {{\n  . = 0x400000;\n  .a : AT(0x900000) {{ *(.d) }}\n  OVERLAY ALIGN(16) : {{ .o1 {{ {member} }} }}\n  \
                 .rest 0x600000 : {{ *(.text .r .d2 .b) }}\n}}\n"
            ),
            &[],
        );
        let mut at: Vec<_> = loads(&t).iter().map(|load| (load[1], load[2])).collect();
        at.sort_unstable();
        assert_eq!(at, [(0x400000, 0x900000), (0x600000, 0x600000)], "{member}:\n{}", t.readelf("-SlW"));
    }
}

#[test]
fn lld_empty_member_with_its_own_load_address_does_not_stretch_its_segment() {
    for middle in
        [".e : AT(0x930000) { e = .; } .t : { *(.text) } :a", ".t : { *(.text) } :a .e : AT(0x930000) { e = .; }"]
    {
        let t = linked(
            "ld.lld",
            &format!(
                "PHDRS {{ a PT_LOAD; b PT_LOAD; }}\nSECTIONS {{\n  . = 0x400000;\n  .s : {{ *(.d) }} :a\n  {middle}\n  \
                 .rest 0x400100 : {{ *(.r .d2 .b) }} :b\n}}\n"
            ),
            &[],
        );
        assert_disjoint(&t);
        let first = loads(&t)[0];
        assert_eq!((first[3], first[4]), (0x25, 0x25), "{middle}:\n{}", t.readelf("-SlW"));
    }
}

#[test]
fn lld_unused_provide_does_not_keep_an_empty_section_in_a_segment() {
    // `.e` is discarded, so its address starts no segment.
    let t = linked(
        "ld.lld",
        "PHDRS { a PT_LOAD; b PT_LOAD; }\nSECTIONS {\n  . = 0x400000;\n  .s : { *(.d) } :a\n  \
         .e 0x530000 : { *(.nothing) PROVIDE(unused = 1); } :b\n  .rest : { *(.text .r .d2 .b) } :b\n}\n",
        &[],
    );
    assert_disjoint(&t);
    assert_eq!(loads(&t).len(), 2, "{}", t.readelf("-SlW"));
}

#[test]
fn gnu_overlay_without_at_loads_where_it_runs_after_an_unmatched_first_member() {
    for lead in ["*(.nothing)", "*(COMMON)", "*(.note*)"] {
        let t = linked(
            "ld.bfd",
            &format!(
                "SECTIONS {{\n  .a : {{ *(.d) }}\n  OVERLAY 0x520000 : {{ .o1 {{ {lead} }} .o2 {{ *(.r) }} }}\n  \
                 .rest : {{ *(.text .d2 .b) }}\n}}\n"
            ),
            &[],
        );
        for load in loads(&t) {
            assert_eq!(load[1], load[2], "{lead}:\n{}", t.readelf("-SlW"));
        }
    }
}

#[test]
fn unused_section_can_take_its_own_load_address_in_its_body() {
    // As the `.ccmram` of STM32 scripts, in a program that puts nothing there.
    for driver in ["ld.bfd", "ld.lld"] {
        for (place, load) in [("> ram AT> rom", 0x8000008), ("> ram", 0x20000000)] {
            let t = linked(
                driver,
                &format!(
                    "MEMORY {{ rom (rx) : ORIGIN = 0x8000000, LENGTH = 64K\n ram (rwx) : ORIGIN = 0x20000000, LENGTH = 64K }}\n\
                     SECTIONS {{\n  .r : {{ *(.r) }} > rom\n  .ccmram : {{ load = LOADADDR(.ccmram); *(.ccmram) end = .; }} {place}\n  \
                     .rest : {{ *(.text .d .d2 .b) }} > ram\n}}\n"
                ),
                &[],
            );
            assert_eq!((symbol(&t, "load"), symbol(&t, "end")), (load, 0x20000000), "{driver} {place}");
        }
    }
}
