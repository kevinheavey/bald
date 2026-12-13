#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]
mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link};

#[test]
fn visibility_accumulates_across_declarations_and_the_winner() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (declaration, definition, visibility) in
        [(".hidden f", "", 2), ("", ".protected f", 3), (".hidden f", ".protected f", 2)]
    {
        let start = assemble(
            dir,
            "a.o",
            &format!(".globl _start\n_start: call f\n{declaration}\n.weak absent\n.hidden absent\n.quad absent\n"),
        );
        let def = assemble(dir, "b.o", &format!(".globl f\n.type f,@function\nf: ret\n{definition}\n"));
        let image = link(dir, &["a.o", "b.o"], false, false);
        let inputs = [&start[..], &def];
        let options = Options::default();
        assert_eq!(validate(&options, &inputs, &image).unwrap().fields, 2);
        let out = parse(&image).unwrap();
        let table = out.sections.iter().find(|s| s.name == b".symtab").unwrap();
        let row = out.symbols.iter().position(|s| s.name == b"f").unwrap();
        assert_eq!(out.symbols[row].vis, visibility);
        let mut bad = image.clone();
        bad[table.offset as usize + 24 * row + 5] = 0;
        assert!(
            matches!(validate(&options, &inputs, &bad), Err(Error::Contradiction(s)) if s.contains("wrong output definition"))
        );
    }
}
