#![cfg(target_os = "linux")]
use bald_test_support_drivers::CheckedCommand;
use std::path::PathBuf;
use std::process::Command;

use crate::support::{link, nm_values};
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::bald_link;

fn gcc(t: &TestDir, flags: &[&str], source: &str, text: &str) -> PathBuf {
    let src = t.write(source, text);
    let object = t.path(&source.replace(".c", ".o"));
    Command::new("gcc").args(flags).arg("-c").arg(&src).arg("-o").arg(&object).checked_output();
    object
}

/// GNU ld evaluates `__data_start__ = _sdata` inside the empty output section
/// as the same address, so all four symbols are 0x20000000 (GNU ld 2.44). A
/// CMSIS startup copying `__data_start__..__data_end__`, or one that pairs one
/// ST and one CMSIS name, reads/writes outside RAM; map and debugger views are
/// wrong.
#[test]
fn gnu_alias_in_an_empty_progbits_output_section_is_not_relocated_twice() {
    let Some(t) = TestDir::requiring(&["gcc", "nm"], "gcc or nm is missing") else {
        return;
    };
    gcc(
        &t,
        &["-O1", "-ffunction-sections", "-fdata-sections"],
        "app.c",
        "unsigned int ticks;\nunsigned int history[8];\nunsigned int unused_calibration = 42;\n\
         void Reset_Handler(void) { for (;;) history[ticks++ & 7] = ticks; }\n",
    );
    t.write("flash.ld",
        "MEMORY\n{\n  FLASH (rx)  : ORIGIN = 0x08000000, LENGTH = 256K\n  RAM   (rwx) : ORIGIN = 0x20000000, LENGTH = 64K\n}\n\
         ENTRY(Reset_Handler)\nSECTIONS\n{\n\
         \x20 .text : { KEEP(*(.isr_vector)) *(.text*) *(.rodata*) _etext = .; } > FLASH\n\
         \x20 _sidata = LOADADDR(.data);\n\
         \x20 .data :\n  {\n    _sdata = .;\n    __data_start__ = _sdata;\n    *(.data*)\n\
         \x20   _edata = .;\n    __data_end__ = _edata;\n  } > RAM AT > FLASH\n\
         \x20 .bss :\n  {\n    _sbss = .;\n    __bss_start__ = _sbss;\n    *(.bss*)\n    *(COMMON)\n\
         \x20   _ebss = .;\n    __bss_end__ = _ebss;\n  } > RAM\n}\n",
    );
    let ld = bald_link(&t, "ld");
    let out = link(&t, &ld, &["--gc-sections", "-T", "flash.ld", "app.o", "-o", "app.elf"]);
    assert!(out.status.success(), "bald: {}", String::from_utf8_lossy(&out.stderr));
    let symbols = nm_values(&t.path("app.elf"));
    let value = |name: &str| symbols.iter().find(|s| s.0 == name).map(|s| s.1);
    assert_eq!(value("_sdata"), Some(0x2000_0000), "{symbols:x?}");
    assert_eq!(value("_edata"), Some(0x2000_0000), "{symbols:x?}");
    // GNU ld 2.44: __data_start__ = __data_end__ = 0x20000000.
    for name in ["__data_start__", "__data_end__"] {
        assert_eq!(value(name), Some(0x2000_0000), "{name}: {symbols:x?}");
    }
}

/// Every OVERLAY member starts at the overlay's VMA, so GNU ld gives the empty
/// member's symbols the overlay address: 0x20001000 for `OVERLAY 0x20001000 :
/// AT (0x08010000)` and 0x20000000 for `OVERLAY : ... } > RAM AT> FLASH` (GNU
/// ld 2.44; 2.42 for ARM). Overlay managers and debuggers that look modules up
/// by these addresses see a bogus module at address 0 / inside another module.
/// Without MEMORY, or in the ld.lld personality, bald agrees with the
/// reference.
#[test]
fn gnu_empty_later_overlay_member_symbols_are_at_the_overlay_address() {
    let Some(t) = TestDir::requiring(&["gcc", "nm"], "gcc or nm is missing") else {
        return;
    };
    gcc(
        &t,
        &["-O1", "-fno-pic"],
        "app.c",
        "__attribute__((section(\".ovl_a\"))) int filter_a(int x) { return x * 3 + 1; }\n\
         int sample;\nvoid Reset_Handler(void) { for (;;) sample = filter_a(sample); }\n",
    );
    let ld = bald_link(&t, "ld");
    let mut failures = Vec::new();
    for (head, tail, base) in [
        ("OVERLAY 0x20001000 : AT (0x08010000)", "}", 0x2000_1000u64),
        ("OVERLAY : NOCROSSREFS", "} > RAM AT> FLASH", 0x2000_0000),
    ] {
        t.write("ovl.ld",
            format!(
                "MEMORY\n{{\n  FLASH (rx)  : ORIGIN = 0x08000000, LENGTH = 256K\n  RAM   (rwx) : ORIGIN = 0x20000000, LENGTH = 64K\n}}\n\
                 ENTRY(Reset_Handler)\nSECTIONS\n{{\n\
                 \x20 .text : {{ *(.text*) *(.rodata*) }} > FLASH\n  {head}\n  {{\n\
                 \x20   .ovl_a {{ _ovl_a_start = .; *(.ovl_a*) _ovl_a_end = .; }}\n\
                 \x20   .ovl_b {{ _ovl_b_start = .; *(.ovl_b*) _ovl_b_end = .; }}\n  {tail}\n\
                 \x20 .data : {{ *(.data*) }} > RAM AT> FLASH\n  .bss : {{ *(.bss*) *(COMMON) }} > RAM\n}}\n"
            ),
        );
        let out = link(&t, &ld, &["-T", "ovl.ld", "app.o", "-o", "app.elf"]);
        assert!(out.status.success(), "bald ({head}): {}", String::from_utf8_lossy(&out.stderr));
        let symbols = nm_values(&t.path("app.elf"));
        let value = |name: &str| symbols.iter().find(|s| s.0 == name).map(|s| s.1);
        assert_eq!(value("_ovl_a_start"), Some(base), "{head}: {symbols:x?}");
        for name in ["_ovl_b_start", "_ovl_b_end"] {
            if value(name) != Some(base) {
                failures.push(format!("{head}: {name} = {:x?} (GNU ld 2.44: {base:#x})", value(name)));
            }
        }
    }
    assert!(failures.is_empty(), "an empty overlay member starts at the overlay's VMA: {failures:#?}");
}

/// An overlay whose first member is empty loads where it runs, even after a
/// section with `AT>`. Taking that section's load region put the overlay on
/// top of the `.bar` that follows it in flash, and the link was refused.
#[test]
fn gnu_overlay_with_an_empty_lead_ignores_the_previous_load_region() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let object =
        t.object("o.s", ".section .a,\"aw\"\n.quad 5\n.section .b,\"aw\"\n.quad 5,6\n.section .bar,\"a\"\n.quad 6\n");
    t.write(
        "overlay.ld",
        "MEMORY { ram : ORIGIN = 0x1000, LENGTH = 0x1000 flash : ORIGIN = 0x8000, LENGTH = 0x4000 }\n\
         SECTIONS { .data : { QUAD(1) } > ram AT> flash\n\
         OVERLAY : { .o1 { *(.none) } .o2 { *(.a) } .o3 { *(.b) } } > ram\n\
         .bar : { *(.bar) } > flash\n\
         o2_load = LOADADDR(.o2); o3_load = LOADADDR(.o3); }\n",
    );
    let ld = bald_link(&t, "ld.bfd");
    let object = object.to_str().unwrap();
    let out = link(&t, &ld, &["-T", "overlay.ld", "-e", "0", object, "-o", "overlay.elf"]);
    assert!(out.status.success(), "bald: {}", String::from_utf8_lossy(&out.stderr));
    let symbols = nm_values(&t.path("overlay.elf"));
    let value = |name: &str| symbols.iter().find(|s| s.0 == name).map(|s| s.1);
    // GNU ld 2.44.
    assert_eq!((value("o2_load"), value("o3_load")), (Some(0x1008), Some(0x1010)), "{symbols:x?}");
}
