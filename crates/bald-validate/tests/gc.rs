#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use common::{assemble, link, run};
use std::process::Command;

const ENTRY: &str = ".globl _start\n_start: lea a(%rip), %rax\nret\n";
const X: &str = ".data\n.globl x\nx: .quad y\n";
const Y: &str = ".section .rodata\n.globl y\ny: .quad x\n";

#[test]
fn equal_size_dead_data_cannot_replace_the_live_bytes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let other = assemble(dir, "other.o", &ENTRY.replace("a(%rip)", "b(%rip)"));
    let a = assemble(dir, "a.o", ".data\n.globl a\na: .quad 41\n");
    let b = assemble(dir, "b.o", ".data\n.globl b\nb: .quad 42\n");
    let opts = Options { gc_sections: true, stripped: true, ..Options::default() };
    let first = link(dir, &["entry.o", "a.o", "b.o"], true, true);
    let second = link(dir, &["other.o", "a.o", "b.o"], true, true);
    let expected = [&entry[..], &a, &b];
    let report = validate(&opts, &expected, &first).unwrap();
    assert_eq!(report, validate(&opts, &[&other, &a, &b], &second).unwrap());
    assert_eq!(first.len(), second.len());
    assert!(matches!(validate(&opts, &expected, &second), Err(Error::Contradiction(_))));
}

#[test]
fn one_edge_brings_a_detached_cycle_into_the_image() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let b = assemble(dir, "b.o", ".section .rodata\n.globl b\nb: .quad a\n");
    let x = assemble(dir, "x.o", X);
    let y = assemble(dir, "y.o", Y);
    // Both versions retain the a <-> b cycle and a local BSS object.
    // Only the last edge in a changes. Neither x nor y is itself a root.
    let left = ".data\n.globl a\na: .quad b, state, ";
    let tail = "\n.bss\nstate: .zero 8\n";
    let closed = assemble(dir, "closed.o", &format!("{left}state{tail}"));
    let open = assemble(dir, "open.o", &format!("{left}x{tail}"));
    let inputs = [&entry[..], &closed, &b, &x, &y];
    let connected = [&entry[..], &open, &b, &x, &y];
    let names = ["entry.o", "closed.o", "b.o", "x.o", "y.o"];
    for stripped in [true, false] {
        let ordinary = Options { stripped, ..Options::default() };
        let gc = Options { gc_sections: true, ..ordinary };
        let small = link(dir, &names, true, stripped);
        let report = validate(&gc, &inputs, &small).unwrap();
        assert_eq!((report.sections, report.fields, report.bytes), (4, 5, 48));
        let extra = link(dir, &names, false, stripped);
        validate(&ordinary, &inputs, &extra).unwrap();
        assert!(matches!(validate(&gc, &inputs, &extra), Err(Error::Contradiction(_))));
        let full = link(dir, &["entry.o", "open.o", "b.o", "x.o", "y.o"], true, stripped);
        let report = validate(&gc, &connected, &full).unwrap();
        assert_eq!((report.sections, report.fields, report.bytes), (6, 7, 64));
        assert!(matches!(validate(&gc, &connected, &small), Err(Error::Contradiction(_))));
    }
}

#[test]
fn a_losing_weak_definition_cannot_keep_its_dependencies_alive() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let weak = assemble(dir, "weak.o", ".data\n.weak a\na: .quad x\n");
    let strong = assemble(dir, "strong.o", ".data\n.globl a\na: .quad 23\n");
    let x = assemble(dir, "x.o", X);
    let y = assemble(dir, "y.o", Y);
    let options = Options { gc_sections: true, stripped: true, ..Options::default() };
    let image = link(dir, &["entry.o", "weak.o", "x.o", "y.o"], true, true);
    let report = validate(&options, &[&entry, &weak, &x, &y], &image).unwrap();
    assert_eq!((report.sections, report.fields, report.bytes), (4, 4, 32));
    let inputs = [&entry[..], &weak, &x, &y, &strong];
    let selected = link(dir, &["entry.o", "weak.o", "x.o", "y.o", "strong.o"], true, true);
    let report = validate(&options, &inputs, &selected).unwrap();
    assert_eq!((report.sections, report.fields, report.bytes), (2, 1, 16));
    assert!(matches!(validate(&options, &inputs, &image), Err(Error::Contradiction(_))));
}

#[test]
fn only_a_live_strong_reference_requires_a_definition() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let start = assemble(dir, "start.o", ".globl _start\n_start: ret\n.data\n.quad absent\n");
    let image = link(dir, &["start.o"], true, false);
    let options = Options { gc_sections: true, ..Options::default() };
    assert_eq!(validate(&options, &[&start], &image).unwrap().fields, 0);
    let live = assemble(dir, "live.o", ".globl _start\n_start: call absent\nret\n");
    assert!(matches!(validate(&options, &[&live], &image), Err(Error::Contradiction(_))));
    run(dir, Command::new(env!("CARGO_BIN_EXE_bald-validate")).args(["--gc-sections", "out", "start.o"]));
    let weak = assemble(dir, "weak.o", ".globl _start\n.weak optional\n_start: .quad optional + 7\n");
    let resolved = link(dir, &["weak.o"], true, false);
    assert_eq!(validate(&options, &[&weak], &resolved).unwrap().fields, 1);
}

#[test]
fn discarded_names_must_disappear_even_when_the_live_bytes_match() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let options = Options { gc_sections: true, ..Options::default() };
    let entry = ".globl _start\n_start: ret\n";
    for binding in [".local", ".globl"] {
        let name = format!("{binding} gone\ngone: .byte 42\n");
        let input = assemble(dir, "input.o", &format!("{entry}.byte 42\n.data\n{name}"));
        let stale = assemble(dir, "stale.o", &format!("{entry}{name}"));
        let image = link(dir, &["input.o"], true, false);
        validate(&options, &[&input], &image).unwrap();
        let wrong = link(dir, &["stale.o"], true, false);
        validate(&options, &[&stale], &wrong).unwrap();
        assert!(matches!(validate(&options, &[&input], &wrong), Err(Error::Contradiction(_))));
    }
}

#[test]
fn explicit_retain_root_follows_an_edge_to_a_different_file() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let start = assemble(dir, "start.o", ".globl _start\n_start: ret\n");
    let kept = assemble(dir, "keep.o", ".section .rodata,\"aR\",@progbits\n.quad x\n");
    let target = assemble(dir, "target.o", ".data\n.globl x\nx: .quad 77\n");
    let options = Options { stripped: true, gc_sections: true, ..Options::default() };
    let inputs = [&start[..], &kept, &target];
    let full = link(dir, &["start.o", "keep.o", "target.o"], true, true);
    let c = validate(&options, &inputs, &full).unwrap();
    assert_eq!((c.sections, c.fields, c.bytes), (3, 1, 17));
    let missing = link(dir, &["start.o", "target.o"], true, true);
    assert!(matches!(validate(&options, &inputs, &missing), Err(Error::Contradiction(_))));
}

#[test]
fn every_three_node_graph_and_root_set() {
    use bald_validate_bindings::{Bindings, gc::discarded};

    let tmp = tempfile::tempdir().unwrap();
    let names = ["a", "b", "c"];
    let objects = ["_start", "a", "b", "c"].map(|name| {
        std::array::from_fn::<_, 8, _>(|mask| {
            let mut source = format!(".globl {name}\n{name}: ret\n");
            for (i, to) in names.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    source.push_str(&format!(".quad {to}\n"));
                }
            }
            assemble(tmp.path(), "node.o", &source)
        })
    });
    // Three possible roots and nine directed edges, including self
    // edges. Compute closure by allowing one intermediate at a time.
    for bits in 0usize..4096 {
        let mut paths: [_; 4] = std::array::from_fn(|i| (bits >> (3 * i)) & 7);
        let inputs: [_; 4] = std::array::from_fn(|i| bald_validate_elf::parse(&objects[i][paths[i]]).unwrap());
        for k in 0..3 {
            let via = paths[k + 1];
            for p in &mut paths {
                if *p & (1 << k) != 0 {
                    *p |= via;
                }
            }
        }
        let groups = bald_validate_groups::select(&inputs).unwrap();
        let mut bindings = Bindings::default();
        for (i, input) in inputs.iter().enumerate() {
            bindings.add(i, input, &groups.discarded).unwrap();
        }
        bindings.complete(false).unwrap();
        let dead =
            discarded(&inputs, &bindings, &groups, |kind| (kind == 1).then_some(8), false, std::iter::empty()).unwrap();
        for (i, input) in inputs.iter().enumerate().skip(1) {
            let section = input.sections.iter().position(|s| s.name == b".text").unwrap();
            assert_eq!(dead.contains(&(i, section)), paths[0] & (1 << (i - 1)) == 0, "edges {bits:012b} node {i}");
        }
    }
}
