#![cfg(target_os = "linux")]
//! Inputs of one output section stay in order when their types differ and a
//! later one is aligned more. The parallel packer finds the runs of an object
//! with many output names in a hash table.

use bald_test_support_host_tools::asm_links::AsmLinks;

fn section(name: &str, kind: &str, align: u32) -> String {
    let symbol = name.rsplit('.').next().unwrap();
    format!(".section {name},\"aw\",@{kind}\n.balign {align}\n.globl {symbol}\n{symbol}: .zero 1\n")
}

/// Link inputs `p1` and so on, of one byte each, alone and in a large link,
/// with one pair of linkers (`AsmLinks::pairs`). They stay in order, and those
/// after the strictest one, `p3`, follow it directly.
fn check(pair: usize, source: &str, count: usize) {
    let Some(t) = AsmLinks::ready(&["clang", "nm"], true) else { return };
    let object = t.obj("names", source);
    let filler: String = (0..8200).map(|i| format!(".section .rodata.{i},\"a\"\n.byte 0\n")).collect();
    let filler = t.obj("filler", &filler);
    for inputs in [vec!["entry.o", &object], vec!["entry.o", &object, &filler]] {
        for linker in &t.pairs()[pair] {
            t.link_ok(linker, &inputs);
            let symbols = t.symbols();
            let found: Vec<u64> = (1..=count).map(|i| symbols[&format!("p{i}")]).collect();
            assert!(found.is_sorted(), "{} {inputs:?}: {found:x?}", linker.display());
            let after: Vec<u64> = found[2..].iter().map(|address| address - found[2]).collect();
            assert_eq!(after, (0..count as u64 - 2).collect::<Vec<_>>(), "{} {inputs:?}", linker.display());
        }
    }
}

#[test]
fn data_of_another_type_follows_the_latest_run() {
    let names: String = (0..40).map(|i| format!(".section custom{i},\"a\"\n.byte {i}\n")).collect();
    let source = [
        section(".data.p1", "progbits", 1),
        section(".data.p2", "progbits", 16),
        names,
        section(".data.p3", "progbits", 64),
        section(".data.p4", "nobits", 1),
        section(".data.p5", "progbits", 1),
    ];
    check(0, &source.concat(), 5);
}

#[test]
fn a_run_of_another_type_does_not_stand_for_its_name() {
    let source = [
        section(".bss.p1", "nobits", 1),
        section(".bss.p2", "progbits", 64),
        section(".bss.p3", "progbits", 128),
        section(".bss.p4", "nobits", 1),
    ];
    check(0, &source.concat(), 4);
}

#[test]
fn lld_keeps_notes_between_other_inputs_of_their_name() {
    let source: String = ["progbits", "note", "progbits"]
        .iter()
        .zip(1..)
        .map(|(kind, i)| format!(".section custom,\"aw\",@{kind},unique,{i}\n.globl p{i}\np{i}: .zero 1\n"))
        .collect();
    check(1, &source, 3);
}
