//! Script and `--defsym` expression values, script-defined symbols and
//! sections, and placed sections' segments, compared with GNU ld 2.44 and
//! LLD.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gnu_ld;
use bald_test_support_lld::{Flavor, reference_lld_path};

#[test]
fn placed_data_stays_out_of_the_code_segment() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let data = t.obj("data", ".data\n.quad 7\n.bss\n.zero 8\n.section .note.GNU-stack,\"\",@progbits\n");
    for linker in t.pairs().iter().flatten() {
        for option in ["-Tdata=0x600000", "-Tbss=0x700000", "--section-start=.missing=0x800000"] {
            t.link_ok(linker, &["entry.o", &data, "-z", "separate-code", option]);
            let headers = t.readelf("-lW");
            let first = headers.lines().find(|line| line.contains(" LOAD ")).unwrap();
            assert!(first.contains('R') && !first.contains('E'), "{} {option}: {first}", linker.display());
        }
    }
}

#[test]
fn lld_sizes_a_missing_section_zero_where_gnu_refuses() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    for linker in t.lld_pair(Flavor::LdLld) {
        t.link_ok(&linker, &["entry.o", "--defsym=result=SIZEOF(.absent)"]);
        assert_eq!(t.symbols()["result"], 0, "{}", linker.display());
        assert!(!t.link(&linker, &["entry.o", "--defsym=result=ADDR(.absent)"]).status.success());
    }
    assert!(!t.link(&t.bald("ld.bfd"), &["entry.o", "--defsym=result=SIZEOF(.absent)"]).status.success());
}

#[test]
fn lld_script_file_patterns_do_not_load_objects() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let obj = t.obj("extra", ".data\n.globl extra\nextra: .quad 42\n.section .note.GNU-stack,\"\",@progbits\n");
    for name in ["missing.o", &obj] {
        t.write("s.ld", &format!("SECTIONS {{ .extra : {{ {name}(.data) }} }} INSERT AFTER .text;"));
        for linker in t.lld_pair(Flavor::LdLld) {
            t.link_ok(&linker, &["entry.o", "-T", "s.ld"]);
            assert!(!t.symbols().contains_key("extra"), "{} {name}", linker.display());
        }
    }
}

/// GNU retains its octal convention.
#[test]
fn defsym_leading_zeros_are_decimal_to_lld_and_octal_to_gnu() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    for linker in t.lld_pair(Flavor::LdLld) {
        for (text, expected) in [("010", 10), ("017", 17), ("009", 9), ("+020", 20)] {
            let joined = format!("--defsym=value={text}");
            let separate = format!("value={text}");
            for option in [&[joined.as_str()][..], &["--defsym", &separate]] {
                t.link_ok(&linker, &[&["entry.o"], option].concat());
                assert_eq!(t.symbols()["value"], expected, "{} {option:?}", linker.display());
            }
        }
    }
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        t.link_ok(&linker, &["entry.o", "--defsym=value=010"]);
        assert_eq!(t.symbols()["value"], 8, "{}", linker.display());
    }
}

#[test]
fn lld_script_literals_take_decimal_and_suffixed_forms() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    for linker in t.lld_pair(Flavor::LdLld) {
        for (literal, expected) in
            [("010", 10), ("019", 19), ("01K", 1024), ("10K", 10240), ("1m", 1 << 20), ("0x1f", 31)]
        {
            t.write("s.ld", &format!("value = {literal} + 1;"));
            t.link_ok(&linker, &["entry.o", "-T", "s.ld"]);
            assert_eq!(t.symbols()["value"], expected + 1, "{} script {literal}", linker.display());
            t.link_ok(&linker, &["entry.o", &format!("--defsym=value={literal}+1")]);
            assert_eq!(t.symbols()["value"], expected + 1, "{} defsym {literal}", linker.display());
        }
        for literal in ["101b", "17o", "0x10K", "$10", "1G", "0x", "0b101"] {
            t.write("s.ld", &format!("value = {literal};"));
            assert!(!t.link(&linker, &["entry.o", "-T", "s.ld"]).status.success(), "{} {literal}", linker.display());
        }
    }
    t.link_ok(&t.bald("ld.bfd"), &["entry.o", "--defsym=value=010+1"]);
    assert_eq!(t.symbols()["value"], 9);
}

#[test]
fn a_script_only_tbss_is_a_tls_section() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    t.write("s.ld", "SECTIONS { . = 0x400000; .text : { *(.text) } .tbss : { . += 0x20; } }");
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        t.link_ok(&linker, &["entry.o", "-T", "s.ld"]);
        let headers = t.readelf("-SW");
        let tbss = headers.lines().find(|line| line.contains(".tbss") && line.contains("NOBITS")).unwrap();
        assert!(tbss.split_whitespace().any(|field| field == "WAT"), "{}: {tbss}", linker.display());
    }
}

#[test]
fn hidden_script_symbols_are_local() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    t.write("s.ld", "HIDDEN(hidden_value = 7); PROVIDE_HIDDEN(provided_value = 9);");
    let user = t.obj("uses", ".data\n.quad provided_value\n");
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        t.link_ok(&linker, &["entry.o", &user, "-T", "s.ld"]);
        for name in ["hidden_value", "provided_value"] {
            assert_eq!(t.symbol(name)[4..], ["LOCAL", "DEFAULT", "ABS", name], "{}", linker.display());
        }
    }
}

#[test]
fn nobits_placed_in_code_is_written_as_zeros() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy", "readelf"], true) else { return };
    let obj = t.obj("zeros", ".text\n.globl _start\n_start: ret\n.bss\n.zero 16\n");
    t.write("s.ld", "SECTIONS { .text : { *(.text) *(.bss) } }");
    let expected = [&[0xc3][..], &[0; 16]].concat();
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        t.link_ok(&linker, &[&obj, "-T", "s.ld", "--oformat=binary"]);
        assert_eq!(std::fs::read(t.path("out")).unwrap(), expected, "{}", linker.display());
        for options in [&[][..], &["-r"]] {
            t.link_ok(&linker, &[options, &[&obj, "-T", "s.ld"]].concat());
            assert_eq!(t.dump(".text"), expected, "{} {options:?}", linker.display());
        }
    }
    let bald = t.bald("ld.bfd");
    for count in [1, 2] {
        t.obj("zeros", &format!(".text\n.globl _start\n_start:\n.rept {count}\nnop\n.endr\nret\n.bss\n.zero 16\n"));
        t.link_to_ok(&bald, "out", &["--incremental", &obj, "-T", "s.ld"], true);
        assert!(t.dump(".text").ends_with(&[0; 16]), "{count}");
    }
    let (warm, addresses) = (t.dump(".text"), t.symbols());
    t.link_to_ok(&bald, "out", &["--incremental", &obj, "-T", "s.ld"], false);
    assert_eq!((t.dump(".text"), t.symbols()), (warm, addresses));
}

/// A `--defsym` given after `-T` is assigned after the script's SECTIONS,
/// so an output section body that sets `.` from it reads it before it is
/// assigned. GNU ld 2.44 and LLD use its value anyway (LLD reports a
/// backwards `.` only once the layout has settled); Bald under its LLD
/// names read it as 0 and refused the link with "`.` moved backwards".
/// A number assigned to `.` in a section is an offset from the section's
/// start in every Bald personality, as in GNU ld, so GNU ld is the
/// reference for the values; real LLD reads the same numbers as addresses
/// and refuses these scripts.
#[test]
fn dot_set_from_a_later_defsym_reads_its_value() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let obj = t.obj("payload", ".section .a,\"a\"\n.byte 1\n");
    let cases: [(&str, &str, &[&str]); 4] = [
        ("", ". = SIZE;", &["--defsym=SIZE=0x40"]),
        ("", ". = SIZE + 0x10;", &["--defsym", "SIZE=0x40"]),
        ("", ". = A;", &["--defsym=B=0x3c", "--defsym=A=B+4"]),
        ("FROM_SCRIPT = SIZE;", ". = FROM_SCRIPT;", &["--defsym=SIZE=0x40"]),
    ];
    for (top, body, defsyms) in cases {
        let sections = format!(".text 0x400000 : {{ *(.text) }} .a 0x500000 : {{ *(.a) {body} here = .; }}");
        t.write("s.ld", &format!("{top} SECTIONS {{ {sections} }}"));
        t.link_ok(&gnu_ld(), &[&["entry.o", &obj, "-T", "s.ld"], defsyms].concat());
        let expected = t.symbols()["here"];
        assert!(expected == 0x500040 || expected == 0x500050, "GNU ld {body}: {expected:#x}");
        for name in ["ld.lld", "ld.gold", "ld", "ld.bfd"] {
            for after in [false, true] {
                let script = ["entry.o", &obj, "-T", "s.ld"];
                let args = if after { [&script[..], defsyms].concat() } else { [defsyms, &script[..]].concat() };
                t.link_ok(&t.bald(name), &args);
                assert_eq!(t.symbols()["here"], expected, "{name} {body} {defsyms:?} after -T: {after}");
            }
        }
    }
    // An address read from the later `--defsym` still moves `.` back; the
    // diagnostic names its real value, as LLD's does.
    t.write("s.ld", "SECTIONS { .text 0x400000 : { *(.text) } .a 0x500000 : { *(.a) . = ABSOLUTE(SIZE); } }");
    for linker in [reference_lld_path(Flavor::LdLld), t.bald("ld.lld"), t.bald("ld.gold")] {
        let output = t.link(&linker, &["entry.o", &obj, "-T", "s.ld", "--defsym=SIZE=0x40"]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("to 0x40"), "{}: {stderr}", linker.display());
    }
}

/// Linux puts _stext inside .text and _etext just outside it. Their
/// difference is a length in the ORC lookup expression. Counting the
/// section base twice silently adds padding at low addresses and makes
/// the location counter wrap at the kernel's high address.
#[test]
fn kernel_orc_table_uses_the_length_between_two_location_symbols() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let obj = t.obj("kernel", ".text\n.globl _start\n_start: .space 511\n.section .orc_unwind,\"a\"\n.space 16\n");
    for base in [0x3000u64, 0xffff_ffff_8100_0000] {
        let script = format!(
            r#"
            SECTIONS {{
                . = {base:#x};
                .text : {{ _stext = .; *(.text) }}
                _etext = .;
                .orc_unwind : {{ *(.orc_unwind) }}
                text_size = _etext - _stext;
                . = ALIGN(4);
                .orc_lookup : {{
                    orc_lookup = .;
                    . += (((text_size + (1 << 8) - 1) / (1 << 8)) + 1) * 4;
                    orc_lookup_end = .;
                }}
            }}
        "#
        );
        t.write("kernel.lds", &script);
        for linker in t.gnu_lld_and_bald() {
            t.link_ok(&linker, &["-T", "kernel.lds", &obj]);
            let symbols = t.symbols();
            assert_eq!(symbols["text_size"], 511, "{}", linker.display());
            assert_eq!(symbols["orc_lookup"], base + 0x210, "{}", linker.display());
            assert_eq!(symbols["orc_lookup_end"], base + 0x21c, "{}", linker.display());
        }
    }
}
