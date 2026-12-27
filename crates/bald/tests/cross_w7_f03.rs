#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::{bald_ok, read_at_va, readelf_stdout, sym_addr};
use std::process::Command;

/// GNU ld 2.44 retains A through -r but addresses the TLS slot itself in a DSO.
/// Find the slots by loader records so GOT ordering and header size can vary.
#[test]
fn m68k_tls_slot_addends() {
    let Some(t) = TestDir::with_tools(&["m68k-linux-gnu-as", "llvm-nm", "readelf"]) else { return };
    let src = t.write(
        "slots.s",
        r#"
.section .tdata,"awT",@progbits
.long 11
.globl gd,ldvar,ie
.hidden ldvar
gd: .long 21
ldvar: .long 31
ie: .long 41
.text
.globl fields
fields:
.macro slots model,sym
.irp a,0,-4,4,-128,127
.reloc .,R_68K_TLS_\model\()8,\sym+\a
.byte 0
.reloc .,R_68K_TLS_\model\()16,\sym+\a
.short 0
.reloc .,R_68K_TLS_\model\()32,\sym+\a
.long 0
.endr
.endm
slots GD,gd
slots LDM,ldvar
slots IE,ie
"#,
    );
    let obj = t.path("slots.o");
    output_ok(Command::new("m68k-linux-gnu-as").arg("-o").arg(&obj).arg(src), "slots.s");
    let partial = t.path("partial.o");
    bald_ok(&partial, &["-r"], &[&obj]);
    // The partial link must still leave the signed addends for a final linker.
    let records = |path: &std::path::Path| {
        readelf_stdout(&["-rW"], path)
            .lines()
            .filter(|line| line.contains("R_68K_TLS_"))
            .map(|line| line.split_whitespace().skip(2).collect::<Vec<_>>().join(" "))
            .collect::<Vec<_>>()
    };
    assert_eq!(records(&obj), records(&partial));
    for input in [&obj, &partial] {
        let dso = t.path("slots.so");
        bald_ok(&dso, &["-shared"], &[input]);
        let got = sym_addr(&dso, "_GLOBAL_OFFSET_TABLE_");
        let relocs = readelf_stdout(&["-rW"], &dso);
        let slot = |kind: &str, symbol: Option<&str>| {
            let line = relocs
                .lines()
                .find(|line| {
                    let mut words = line.split_whitespace();
                    words.nth(2) == Some(kind) && words.nth(1) == symbol
                })
                .expect(kind);
            u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
        };
        let gd = slot("R_68K_TLS_DTPMOD32", Some("gd"));
        assert_eq!(gd + 4, slot("R_68K_TLS_DTPREL32", Some("gd")));
        let ldm = slot("R_68K_TLS_DTPMOD32", None);
        let ie = slot("R_68K_TLS_TPREL32", Some("ie"));
        let mut address = sym_addr(&dso, "fields");
        for target in [gd, ldm, ie] {
            let d = i8::try_from(target - got).unwrap() as u8;
            let expected = [d, 0, d, 0, 0, 0, d].repeat(5);
            assert_eq!(read_at_va(&dso, address, expected.len()), expected);
            address += expected.len() as u64;
        }
    }
}
