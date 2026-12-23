//! `--section-ordering-file` over a `-T` script.

use crate::support::nm_values;
use bald_test_support_host_tools::asm_links::AsmLinks;

/// GNU ld 2.44 places an ordering file's statements before the first input
/// pattern of the output they name, repeated ones in file order. A section
/// still goes to the first pattern that matches it, wherever the file names
/// it. Bald tried the script's own patterns first, so `*(.text .text.*)`
/// left the file without effect.
#[test]
fn ordering_file_statements_come_before_the_scripts_own_patterns() {
    let Some(t) = AsmLinks::ready(&["as"], false) else { return };
    t.write(
        "a.s",
        ".globl a,b,c,d,x\n.section .text.a,\"ax\"\na: .byte 1\n.section .text.b,\"ax\"\nb: .byte 2\n\
         .section .text.c,\"ax\"\nc: .byte 3\n.section .text.d,\"ax\"\nd: .byte 4\n.data\nx: .byte 5\n",
    );
    t.tool("as", &["--64", "a.s", "-o", "a.o"]);
    let sections = "SECTIONS { . = 0x10000; .text : { start = .; BYTE(9) *(.text .text.*) } .data : { *(.data) } }";
    // MEMORY and definitions replay the script from a copy.
    let memory = "MEMORY { all (rwx) : ORIGIN = 0x10000, LENGTH = 1M }";
    t.write("order", ".text : { first = .; *(.text.c) }\n.data : { *(.text.d) }\n.text : { second = .; *(.text.b) }\n");
    let expected = [
        ("a", 0x10003),
        ("b", 0x10002),
        ("c", 0x10001),
        ("d", 0x10004),
        ("first", 0x10001),
        ("second", 0x10002),
        ("start", 0x10000),
        ("x", 0x10005),
    ];
    for (memory, define) in [("", None), (memory, None), ("", Some("extra=a")), (memory, Some("extra=7"))] {
        t.write("s.ld", &format!("{memory} {sections}"));
        let mut args = vec!["-T", "s.ld", "--section-ordering-file", "order", "-e", "a", "a.o"];
        args.extend(define.map(|define| ["--defsym", define]).into_iter().flatten());
        let result = t.link_to(&t.bald("ld.bfd"), "out", &args, false);
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        let mut symbols = nm_values(&t.path("out"));
        symbols.retain(|(name, _)| name != "extra");
        symbols.sort();
        assert_eq!(symbols, expected.map(|(name, value)| (name.to_owned(), value)), "{memory} {define:?}");
    }
}

/// Without a script, a second description of `.text` in the ordering file
/// still precedes the rest of the output. Bald let the rest follow the first.
#[test]
fn repeated_outputs_of_an_ordering_file_stay_together_in_the_default_layout() {
    let Some(t) = AsmLinks::ready(&["as"], false) else { return };
    let code = |name: &str| format!(".globl {name}\n.section .text.{name},\"ax\"\n{name}: .byte 1\n");
    t.write("a.s", &["a", "b", "c", "d"].map(code).concat());
    t.tool("as", &["--64", "a.s", "-o", "a.o"]);
    t.write("order", ".text : { *(.text.c) }\n.data : { *(.data.x) }\n.text : { second = .; *(.text.b) }\n");
    t.link_to_ok(&t.bald("ld.bfd"), "out", &["--section-ordering-file", "order", "-e", "a", "a.o"], false);
    let symbols = nm_values(&t.path("out"));
    let at = |name: &str| symbols.iter().find(|symbol| symbol.0 == name).unwrap().1 - 0x40_1000;
    assert_eq!(["c", "b", "second", "a", "d"].map(at), [0, 1, 1, 2, 3]);
}
