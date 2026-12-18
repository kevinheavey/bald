#![cfg(target_os = "linux")]
//! GNU ld ends the last FILE scope with an empty-named STT_FILE before the
//! linker's local symbols only when it wrote some FILE symbol
//! (`filesym_count`): inputs without `.file` get none.

use crate::support::Dir;

fn empty_file_symbols(dir: &Dir, source: &str) -> usize {
    dir.assemble("s", source);
    dir.link("gnu", &["-shared", "s.o", "-o", "out.so"]);
    let text = dir.readelf(&["-sW", "out.so"]);
    let symtab = &text[text.find("'.symtab'").expect(&text)..];
    symtab.lines().filter(|line| line.contains(" FILE ") && line.trim_end().ends_with("ABS")).count()
}

#[test]
fn gnu_empty_file_symbol_only_after_file_symbols() {
    let dir = Dir::new("bald-empty-file-sym");
    // Without `.file`, as writes no FILE symbol, and no local symbol here
    // makes bald name the file: `_DYNAMIC` alone is linker-made.
    assert_eq!(empty_file_symbols(&dir, ".globl f\nf: ret\n"), 0);
    assert_eq!(empty_file_symbols(&dir, ".file \"s.c\"\n.globl f\nf: ret\n"), 1);
}

#[test]
fn synthesized_file_precedes_locals_across_parallel_chunks() {
    use std::fmt::Write as _;
    let dir = Dir::new("bald-synthesized-file");
    let mut source = String::from(".text\n.globl _start\n_start: ret\n");
    for i in 0..65537 {
        writeln!(source, "item{i}: .byte 0").unwrap();
    }
    dir.assemble("items", &source);
    for threads in ["--threads=1", "--threads=4"] {
        dir.link("gnu", &[threads, "--no-incremental", "items.o", "-o", "out"]);
        let text = dir.readelf(&["-sW", "out"]);
        let mut symbols = text.lines().filter(|row| row.contains(" FILE ") || row.contains(" item"));
        let file = symbols.next().unwrap();
        assert!(file.contains(" FILE ") && file.ends_with(" items.o"), "{file}");
        for i in 0..65537 {
            let row = symbols.next().unwrap();
            assert!(row.ends_with(&format!(" item{i}")), "{row}");
        }
        assert!(symbols.all(|row| !row.ends_with(" items.o")));
    }
}
