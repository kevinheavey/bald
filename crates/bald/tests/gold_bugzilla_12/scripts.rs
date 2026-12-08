//! Linker scripts: program headers, orphans, KEEP and expressions.

use super::*;

/// Gold PR 21585: with gold's `script_test_13.t` (`.text` at 0 and
/// `.rela.dyn` at 0x10000) gold emitted a PT_PHDR that no PT_LOAD covered,
/// which readelf reports as an error. A PT_PHDR, if present, must lie
/// inside a PT_LOAD.
#[test]
fn pr_21585_phdr_segment_is_covered_by_a_load_segment() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "s.c", "extern int a;\nint* pa = &a;\n", &["-O0", "-fPIC"]);
    f.write(
        "s.t",
        "SECTIONS\n{\n\t.text 0 : { *(.text) }\n\n\t.rela.dyn 0x10000 : { *(.rela.init) }\n\
         \t.rel.dyn 0x10000 : { *(.rela.init) }\n}\n",
    );
    f.gold_ok(&["-shared", "-o", "s.so", "s.o", "-T", "s.t"]);
    let segments = f.segments("s.so");
    let loads: Vec<_> = segments.iter().filter(|s| s.0 == "LOAD").collect();
    for phdr in segments.iter().filter(|s| s.0 == "PHDR") {
        let covered = loads.iter().any(|l| l.1 <= phdr.1 && phdr.1 + phdr.3 <= l.1 + l.3);
        assert!(covered, "PT_PHDR {phdr:?} is outside every PT_LOAD: {segments:?}");
    }
}

/// Gold PR 21682: `--orphan-handling=error --gc-sections` reported the
/// linker's own `.symtab`, `.strtab` and `.shstrtab` as unplaced orphans.
/// Those sections are never orphans: with a script that places every input
/// section the link must succeed.
#[test]
#[ignore = "Bald has this bug (gold PR 21682): ld.lld 18 also reports .symtab, .strtab and .shstrtab under --orphan-handling=error (gold PR 21682)"]
fn pr_21682_orphan_handling_error_ignores_symbol_and_string_tables() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("a", ".text\n.globl _start\n_start:\n ret\n.section .text.unused,\"ax\"\nunused: ret\n.data\nd: .long 1\n");
    f.write(
        "s.t",
        "SECTIONS {\n  .text : { *(.text .text.*) }\n  .data : { *(.data) }\n  .bss : { *(.bss) }\n\
         .comment 0 : { *(.comment) }\n}\n",
    );
    let out = f.gold(&["-T", "s.t", "--orphan-handling=error", "--gc-sections", "a.o", "-o", "a"]);
    let text = no_crash(&out, "--orphan-handling=error");
    for table in [".symtab", ".strtab", ".shstrtab"] {
        assert!(!text.contains(table), "{table} reported as an orphan:\n{text}");
    }
    assert!(out.status.success(), "{text}");
    assert!(f.section("a", ".symtab").is_some());
}

/// Gold PR 21751: with a -T script containing `KEEP (*(.eh_frame))`,
/// gold's --gc-sections kept every function `.eh_frame` refers to, so an
/// unused C++ function survived (GNU ld removes it). KEEP on `.eh_frame`
/// must not make the FDEs' functions GC roots.
#[test]
fn pr_21751_keep_eh_frame_does_not_keep_unused_functions() {
    let Some(f) = Fixture::native(&["gcc", "g++"]) else { return };
    f.cc("gcc", "call.c", "void call(void)\n{\n}\n", &["-ffunction-sections"]);
    f.cc(
        "gcc",
        "main.c",
        "extern void call(void);\nint main(void)\n{\n    call();\n    return 0;\n}\n",
        &["-ffunction-sections"],
    );
    f.cc("g++", "unused.cpp", "void unused(void)\n{\n}\n", &["-ffunction-sections", "-fno-exceptions"]);
    f.write(
        "s.t",
        "SECTIONS {\n  . = 0x400000;\n  .text : { *(.text .text.*) }\n\
         .eh_frame : ONLY_IF_RO { KEEP (*(.eh_frame)) *(.eh_frame.*) }\n\
         .data : { *(.data) }\n  .bss : { *(.bss) }\n}\n",
    );
    f.gold_ok(&["-r", "main.o", "call.o", "unused.o", "-o", "bla.o"]);
    for inputs in [&["bla.o"][..], &["main.o", "call.o", "unused.o"]] {
        let args = [&["--gc-sections", "-T", "s.t", "-e", "main", "-o", "t"], inputs].concat();
        f.gold_ok(&args);
        assert!(f.symbol("t", "main").is_some() && f.symbol("t", "call").is_some());
        assert_eq!(f.symbol("t", "_Z6unusedv"), None, "unused() survived --gc-sections ({inputs:?})");
    }
}

/// Gold PR 22268: `foo = ~0xFF` (no space after `~`) in a script: GNU ld
/// once took `~0xFF` for a symbol name; both linkers now accept it. It
/// must evaluate to the complement of 0xff, like `~ 0xFF`.
#[test]
fn pr_22268_complement_of_a_number_without_space() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("a", ".text\n.globl _start\n_start: ret\n");
    f.write("s.t", "SECTIONS { . = 0x10000; .text : { *(.text) } foo = ~0xFF; bar = ~ 0xFF; }\n");
    f.gold_ok(&["-T", "s.t", "a.o", "-o", "a"]);
    assert_eq!(f.symbol("a", "foo"), Some(!0xff_u64));
    assert_eq!(f.symbol("a", "bar"), Some(!0xff_u64));
}

/// Gold PR 22344: `symbol = DEFINED(symbol) ? symbol : default_value;`
/// evaluated to 1 instead of the default when nothing else defined
/// `symbol`. It must take the default then, and keep an existing
/// definition from --defsym or an input object.
#[test]
fn pr_22344_defined_conditional_takes_default() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("a", ".text\n.globl _start\n_start: ret\n.globl objsym\n.set objsym, 0x77\n");
    f.write(
        "s.t",
        "SECTIONS { . = 0x10000; .text : { *(.text) } }\n\
         symbol = DEFINED(symbol) ? symbol : 0x1234;\n\
         cmdsym = DEFINED(cmdsym) ? cmdsym : 0x99;\n\
         objsym = DEFINED(objsym) ? objsym : 0x88;\n",
    );
    f.gold_ok(&["-T", "s.t", "a.o", "-o", "a", "--defsym", "cmdsym=0x55"]);
    assert_eq!(f.symbol("a", "symbol"), Some(0x1234));
    assert_eq!(f.symbol("a", "cmdsym"), Some(0x55));
    assert_eq!(f.symbol("a", "objsym"), Some(0x77));
}
