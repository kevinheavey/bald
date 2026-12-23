//! Data and commons that a script puts beside code, and sections it keeps
//! out of memory.
use crate::support::nm_values;
use bald_test_support_host_tools::asm_links::AsmLinks;

fn value(symbols: &[(String, u64)], name: &str) -> u64 {
    symbols.iter().find(|symbol| symbol.0 == name).unwrap_or_else(|| panic!("no {name}: {symbols:x?}")).1
}

/// `(INFO)`, `(COPY)` and `(DSECT)` sections take no room in a raw image, as
/// in GNU ld 2.44. Firmware scripts put them at address 0 beside the code,
/// and Bald reported an overlap.
#[test]
fn raw_images_ignore_the_addresses_of_unloaded_sections() {
    let Some(t) = AsmLinks::ready(&["as"], false) else { return };
    t.write("a.s", ".text\nret\nnop\n.section .cmt,\"\"\n.ascii \"note\"\n");
    t.tool("as", &["--64", "a.s", "-o", "a.o"]);
    for (kept_out, code) in [
        (".cmt 0 (INFO) : { *(.cmt) }", ".text 0 : { *(.text) }"),
        (".cmt 0 (COPY) : { *(.cmt) }", ".text 0 : { *(.text) }"),
        (".ver 0 (DSECT) : { LONG(1) LONG(2) } .stack 0 (COPY) : { LONG(1) . += 0x100; }", ".text 0 : { *(.text) }"),
        (".cmt (INFO) : { *(.cmt) }", ".text 0 : { *(.text) }"),
    ] {
        for body in [format!("{code} {kept_out}"), format!("{kept_out} {code}")] {
            t.write("s.ld", &format!("SECTIONS {{ {body} /DISCARD/ : {{ *(.cmt .note*) }} }}"));
            let bytes = t.link_to_ok(&t.bald("ld.bfd"), "out", &["--oformat=binary", "-T", "s.ld", "a.o"], false);
            assert_eq!(bytes, [0xc3, 0x90], "{body}");
        }
    }
}

/// LLD 23 gives a common symbol a writable section, which
/// `INPUT_SECTION_FLAGS` can select. Bald tested it as one without flags and
/// put it after `bss_end`, where startup code does not clear it.
#[test]
fn input_section_flags_select_commons_in_lld_mode() {
    let Some(t) = AsmLinks::ready(&["as"], false) else { return };
    t.write("a.s", ".text\nret\n.comm common,32,16\n.bss\n.globl own\nown: .skip 4\n");
    t.tool("as", &["--64", "a.s", "-o", "a.o"]);
    for (output, flags, inside) in [
        (".bss", "SHF_ALLOC & SHF_WRITE", true),
        (".mine", "SHF_WRITE", true),
        (".bss", "SHF_ALLOC & !SHF_EXECINSTR", true),
        (".mine", "SHF_ALLOC & !SHF_WRITE", false),
    ] {
        t.write(
            "s.ld",
            &format!(
                "SECTIONS {{ .text : {{ *(.text) }}
                 {output} : {{ bss_start = .; INPUT_SECTION_FLAGS({flags}) *(.bss COMMON) bss_end = .; }} }}"
            ),
        );
        t.link_to_ok(&t.bald("ld.lld"), "out", &["-T", "s.ld", "a.o"], false);
        let symbols = nm_values(&t.path("out"));
        let (start, end) = (value(&symbols, "bss_start"), value(&symbols, "bss_end"));
        assert_eq!((start..end).contains(&value(&symbols, "common")), inside, "{output} {flags}: {symbols:x?}");
    }
}

/// The no-ops that pad code end where a script's data begins. A partial link
/// ran them on to the next input, as did LLD mode in `.init`, so the last one
/// took in the script's `ret`.
#[test]
fn padding_no_ops_end_at_script_data() {
    let Some(t) = AsmLinks::ready(&["as"], false) else { return };
    t.write("a.s", ".section .init,\"ax\"\n.globl _init\n_init: nop\nnop\nnop\n");
    t.tool("as", &["--64", "a.s", "-o", "a.o"]);
    t.write("s.ld", "SECTIONS { .init 0x400000 : { *(.init) . = ALIGN(8); BYTE(0xc3) } }");
    // GNU ld 2.44 writes these five bytes of padding.
    let expected = [0x90, 0x90, 0x90, 0x0f, 0x1f, 0x44, 0, 0, 0xc3];
    for (linker, partial) in [("ld.bfd", true), ("ld.bfd", false), ("ld.lld", false)] {
        let mut args = vec!["-m", "elf_x86_64", "-T", "s.ld", "a.o"];
        args.extend(partial.then_some("-r"));
        // The second link writes over the first one's output.
        for run in 0..2 {
            t.link_to_ok(&t.bald(linker), "out", &args, run == 1);
            assert_eq!(t.dump(".init"), expected, "{linker} {partial} {run}");
        }
    }
}

/// Zeroed variables inside an executable section are not padding either.
#[test]
fn padding_no_ops_leave_zeroed_inputs_of_a_partial_link() {
    let Some(t) = AsmLinks::ready(&["as"], false) else { return };
    t.write("a.s", ".text\nret\n.bss\n.p2align 2\n.skip 5\n");
    t.write("b.s", ".text\n.p2align 4\nret\n");
    for name in ["a", "b"] {
        t.tool("as", &["--64", &format!("{name}.s"), "-o", &format!("{name}.o")]);
    }
    t.write("s.ld", "SECTIONS { .all : { a.o(.text) a.o(.bss) b.o(.text) } }");
    t.link_to_ok(&t.bald("ld.bfd"), "out", &["-r", "-T", "s.ld", "a.o", "b.o"], false);
    let expected = [0xc3, 0x0f, 0x1f, 0, 0, 0, 0, 0, 0, 0x0f, 0x1f, 0x80, 0, 0, 0, 0, 0xc3];
    assert_eq!(t.dump(".all"), expected);
}
