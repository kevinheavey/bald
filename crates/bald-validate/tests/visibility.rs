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

#[test]
fn lld_localized_hidden_winner_is_not_a_same_named_local() {
    use std::fs;
    use std::os::unix::process::CommandExt;
    use std::process::Command;

    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    assemble(dir, "a.o", ".globl _start\n_start: call f\n.local g\n.type g,@function\ng: ret\n");
    assemble(dir, "b.o", ".globl f\n.protected f\nf: ret\n.weak g\n.hidden g\n.type g,@function\ng: ret\n");
    let args = ["ld.lld", "--no-fork", "--no-incremental", "-static", "-e", "_start", "-o", "out", "a.o", "b.o"];
    let command = bald_validate_invocation::capture(dir, &args.map(Into::into)).unwrap();
    common::run(dir, Command::new(fs::canonicalize(linker).unwrap()).arg0(args[0]).args(&args[1..]));
    let output = fs::read(dir.join("out")).unwrap();
    bald_validate::validate_invocation(&command, &output).unwrap();
    let image = parse(&output).unwrap();
    let symtab = image.sections.iter().find(|s| s.name == b".symtab").unwrap().offset as usize;
    let field = |visibility| {
        let row = image.symbols.iter().position(|s| s.name == b"g" && s.vis == visibility).unwrap();
        assert_eq!(image.symbols[row].bind, 0);
        symtab + 24 * row + 5
    };
    for sites in [vec![field(2)], vec![field(0)], vec![field(0), field(2)]] {
        let mut bad = output.clone();
        for at in sites {
            bad[at] ^= 2;
        }
        assert!(matches!(bald_validate::validate_invocation(&command, &bad), Err(Error::Contradiction(_))));
    }
}
