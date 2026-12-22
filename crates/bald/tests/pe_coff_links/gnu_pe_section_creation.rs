use crate::lld_link_fixture::Image;
use bald_test_support_drivers::write_fixture;
use bald_test_support_pe::pe::{P, bald, pe_section, run, tools};
use std::path::Path;

fn flags(path: &Path, name: &[u8]) -> u32 {
    let image = Image::read(path);
    image.find(name).unwrap_or_else(|| panic!("missing section {}", String::from_utf8_lossy(name))).characteristics
}

#[test]
fn section_creation_and_known_names() {
    bald_test_support_host_tools::skip_unless!(tools());
    for (target, emulation) in [("x86_64-windows-gnu", "i386pep"), ("i686-windows-gnu", "i386pe")] {
        check_creation(target, emulation);
    }
}

fn check_creation(target: &str, emulation: &str) {
    let t = P::new();
    let obj = t.assemble("input", target,
        ".text\n.globl entry\nentry: ret\n.section .wsec,\"dw\"\n.long 7\n.long 0\n.long 0\n.section .rsec,\"dr\"\n.long 9\n");
    for (body, expected) in [
        ("LONG(5)", 0x40000000),
        ("label = .; LONG(5)", 0xc0000000),
        (". = . + 4; LONG(5)", 0xc0000000),
        ("PROVIDE(label = .); LONG(5)", 0xc0000000),
        ("FILL(0); LONG(5)", 0xc0000000),
        ("label = .; *(.rsec) LONG(5)", 0x40000040),
        (". = . + 16;", 0xc0000080),
    ] {
        write_fixture(t.path("script.ld"), format!("SECTIONS {{ .text : {{ *(.text) }} .tab : {{ {body} }} }}"));
        let exe = t.path("image.exe");
        run(bald("entry", &exe).args(["-m", emulation, "-T"]).arg(t.path("script.ld")).arg(&obj));
        assert_eq!(flags(&exe, b".tab"), expected, "{body}");
    }
    for (name, input, expected) in [
        (".text", ".wsec", 0x60000060),
        (".rdata", ".wsec", 0x40000040),
        (".xdata", ".wsec", 0x40000040),
        (".pdata", ".wsec", 0x40000040),
        (".rsrc", ".wsec", 0x40000040),
        (".edata", ".wsec", 0x40000040),
        (".idata", ".rsec", 0x40000040),
        (".tls", ".rsec", 0xc0000040),
        (".bss", ".rsec", 0xc00000c0),
        (".other", ".wsec", 0xc0000040),
        (".arch", ".wsec", 0x42400040),
        (".reloc", ".wsec", 0x42000040),
        (".data", ".rsec", 0xc0000040),
    ] {
        let entry = if name == ".text" { "" } else { ".text : { *(.text) }" };
        let text_input = if name == ".text" { "*(.text)" } else { "" };
        write_fixture(t.path("script.ld"), format!("SECTIONS {{ {entry} {name} : {{ {text_input} *({input}) }} }}"));
        let exe = t.path("image.exe");
        run(bald("entry", &exe).args(["-m", emulation, "-T"]).arg(t.path("script.ld")).arg(&obj));
        assert_eq!(flags(&exe, name.as_bytes()), expected, "{name}");
    }
    let builtin = t.assemble(
        "builtin",
        target,
        ".text\n.globl entry\nentry: ret\n.section .text$w,\"dw\"\n.long 1\n.section .rdata$w,\"dw\"\n.long 2\n",
    );
    for writable in [false, true] {
        let exe = t.path("builtin.exe");
        let mut command = bald("entry", &exe);
        command.args(["-m", emulation]).arg(&builtin);
        if writable {
            command.arg("-N");
        }
        run(&mut command);
        assert_eq!(flags(&exe, b".text"), if writable { 0xe0000060 } else { 0x60000060 });
        assert_eq!(flags(&exe, b".rdata"), 0x40000040);
    }
}

#[test]
fn sweep_exempt_metadata_does_not_mark_dependencies() {
    let Some(t) = P::with_tools_quiet() else { return };
    let obj = t.assemble("gc", "x86_64-windows-gnu",
        ".text\n.globl entry\nentry: ret\n.section .dead,\"dr\"\ndead: .long 23\n.section .rsrcx,\"dr\"\n.quad dead\n.section .idatax,\"dr\"\n.long 1\n.section .pdatax,\"dr\"\n.long 2\n.section .xdatax,\"dr\"\n.long 3\n");
    write_fixture(
        t.path("script.ld"),
        "SECTIONS { .text : { *(.text) } .meta : { *(.rsrc*) *(.idata*) *(.pdata*) *(.xdata*) } .dead : { *(.dead) } }",
    );
    let exe = t.path("image.exe");
    run(bald("entry", &exe).args(["-m", "i386pep", "--gc-sections", "-T"]).arg(t.path("script.ld")).arg(obj));
    assert_ne!(flags(&exe, b".meta"), 0);
    assert_eq!(pe_section(&exe, b".meta").1.len(), 20);
    // A relocation from sweep-exempt metadata must not keep its target.
    let bytes = std::fs::read(&exe).unwrap();
    assert!(!bytes.windows(8).any(|w| w == b".dead\0\0\0"));
}

#[test]
fn generated_tables_are_initialized_after_dot_reservations() {
    let Some(t) = P::with_tools_quiet() else { return };
    let obj = t.assemble("tables", "x86_64-windows-gnu", ".text\n.globl entry\nentry: ret\n.data\n.quad entry\n");
    write_fixture(
        t.path("script.ld"),
        "SECTIONS { .text : { *(.text) } .data : { *(.data) } .edata : { *(.edata) . = . + 16; } .reloc : { *(.reloc) . = . + 16; } }",
    );
    let exe = t.path("image.dll");
    run(bald("entry", &exe)
        .args(["-m", "i386pep", "--shared", "--export-all-symbols", "-T"])
        .arg(t.path("script.ld"))
        .arg(obj));
    assert_eq!(flags(&exe, b".edata"), 0x40000040);
    assert_eq!(flags(&exe, b".reloc"), 0x42000040);
    let exports = pe_section(&exe, b".edata").1;
    assert!(u32::from_le_bytes(exports[20..24].try_into().unwrap()) > 0);
    let relocations = pe_section(&exe, b".reloc").1;
    assert!(u32::from_le_bytes(relocations[..4].try_into().unwrap()) > 0);
}

#[test]
fn generated_tables_preserve_real_bss_input_permissions() {
    let Some(t) = P::with_tools_quiet() else { return };
    let obj = t.assemble("mixed", "x86_64-windows-gnu", ".text\n.globl entry\nentry: ret\n.bss\n.space 8\n");
    for inputs in ["*(.bss) *(.edata)", "*(.edata) *(.bss)"] {
        write_fixture(
            t.path("script.ld"),
            format!("SECTIONS {{ .text : {{ *(.text) }} .tab : {{ {inputs} . = . + 16; }} }}"),
        );
        let exe = t.path("mixed.dll");
        run(bald("entry", &exe)
            .args(["-m", "i386pep", "--shared", "--export-all-symbols", "-T"])
            .arg(t.path("script.ld"))
            .arg(&obj));
        assert_eq!(flags(&exe, b".tab"), 0xc0000040, "{inputs}");
    }
}

#[test]
fn exception_table_is_sorted_in_place_when_exports_follow_other_input() {
    let Some(t) = P::with_tools_quiet() else { return };
    // `.pdata` lists `second` before `first`, so the link must sort it. The
    // script places the synthesized `.edata` after `.rdata` input, giving it
    // a non-zero offset inside its output section.
    let obj = t.assemble(
        "unwind",
        "x86_64-windows-gnu",
        ".text\n.globl entry\nentry: ret\nfirst: ret\nfirst_end:\nsecond: ret\nsecond_end:\n\
         .section .rdata,\"dr\"\n.space 64, 0xaa\n\
         .section .xdata,\"dr\"\nunwind: .long 1\n\
         .section .pdata,\"dr\"\n.rva second\n.rva second_end\n.rva unwind\n.rva first\n.rva first_end\n.rva unwind\n",
    );
    write_fixture(
        t.path("script.ld"),
        "SECTIONS { .text : { *(.text) } .rdata : { *(.rdata) *(.edata) } .xdata : { *(.xdata) } .pdata : { *(.pdata) } }",
    );
    let exe = t.path("unwind.dll");
    run(bald("entry", &exe)
        .args(["-m", "i386pep", "--shared", "--export-all-symbols", "-T"])
        .arg(t.path("script.ld"))
        .arg(obj));
    let pdata = pe_section(&exe, b".pdata").1;
    let begin = |i: usize| u32::from_le_bytes(pdata[i * 12..i * 12 + 4].try_into().unwrap());
    assert!(begin(0) != 0 && begin(0) < begin(1), "unsorted .pdata: {:#x} {:#x}", begin(0), begin(1));
    assert!(pe_section(&exe, b".rdata").1[..64].iter().all(|b| *b == 0xaa));
}

/// A section with no contents defines the symbols its statements assign,
/// moves dot to its address, and is not in the image, as in GNU ld: Windows
/// refuses a section of size zero.
#[test]
fn empty_script_sections_define_their_symbols_and_are_dropped() {
    let Some(t) = P::with_tools_quiet() else { return };
    let obj = t.assemble(
        "empty",
        "x86_64-windows-gnu",
        ".text\n.globl entry\nentry: ret\n.section .tab,\"dw\"\n.quad start, stop\n",
    );
    let exe = t.path("image.exe");
    let base = 0x1_4000_0000;
    for (section, start, stop, table) in [
        (".set 0x140002000 : { start = .; *(.set) stop = .; }", 0x2000, 0x2000, 0x2000),
        (".set 0x140005000 : { start = .; *(.set) stop = .; }", 0x5000, 0x5000, 0x5000),
        (".set : ALIGN(0x4000) { start = .; stop = . + 8; }", 0x4000, 0x4008, 0x4000),
        (".set 0x140002000 : { start = .; . = ALIGN(8); *(.set) . = ALIGN(8); stop = .; }", 0x2000, 0x2000, 0x2000),
        (".set 0x140002000 : { start = .; } stop = ADDR(.set) + SIZEOF(.set);", 0x2000, 0x2000, 0x2000),
        (".set 0x140002000 : { start = .; . = . + 8; stop = .; }", 0x2000, 0x2008, 0x3000),
        (".set 0x140002000 : ALIGN(0x4000) { start = .; LONG(1) stop = .; }", 0x4000, 0x4004, 0x5000),
    ] {
        write_fixture(
            t.path("script.ld"),
            format!(
                "SECTIONS {{ . = 0x140001000; .text : {{ *(.text) }} {section} .tab ALIGN(0x1000) : {{ *(.tab) }} }}"
            ),
        );
        run(bald("entry", &exe).args(["-m", "i386pep", "-T"]).arg(t.path("script.ld")).arg(&obj));
        let (rva, bytes) = pe_section(&exe, b".tab");
        assert_eq!(rva, table, "{section}");
        let words: Vec<_> = bytes.as_chunks::<8>().0[..2].iter().map(|word| u64::from_le_bytes(*word)).collect();
        assert_eq!(words, [base + start, base + stop], "{section}");
        let image = std::fs::read(&exe).unwrap();
        let kept = image.windows(8).any(|name| name == b".set\0\0\0\0");
        assert_eq!(kept, start != table, "{section}");
    }
}
