//! GNU `--gc-sections` evaluates script aliases to find section-relative
//! roots. A chain of ten thousand assignments, each naming the next, must
//! not overflow the stack: GNU ld links it and gives `s0` the chain length.

use bald_test_support_host_tools::asm_links::AsmLinks;
use std::fmt::Write as _;

#[test]
fn gnu_gc_sections_evaluates_a_ten_thousand_deep_script_alias_chain() {
    let t = AsmLinks::new();
    let object = t.obj("t", ".text\n.globl _start\n_start: ret\n");
    let mut script = String::from("s10000 = 0;\n");
    for i in (0..10000).rev() {
        writeln!(script, "s{i} = s{} + 1;", i + 1).unwrap();
    }
    t.write("chain.ld", &script);
    let chain = t.path("chain.ld");
    t.link_ok(&t.bald("ld.bfd"), &["--gc-sections", &object, chain.to_str().unwrap()]);
    assert_eq!(t.symbol_value("s0"), 10000);
}
