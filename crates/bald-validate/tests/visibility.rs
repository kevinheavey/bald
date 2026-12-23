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
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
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

#[test]
fn every_three_file_winner_and_reference_strength() {
    use bald_validate_bindings::{Bindings, Error::Contradiction};

    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // Rank zero is absence. Each of three independent object occurrences
    // may also supply a weak, tentative or strong object definition.
    let bytes = [
        ".data\n",
        ".data\n.weak f\n.type f,@object\nf: .long 1\n",
        ".comm f,4,4\n",
        ".data\n.globl f\n.type f,@object\nf: .long 2\n",
    ]
    .map(|s| assemble(dir, "definition.o", s));
    let choices = bytes.each_ref().map(|b| parse(b).unwrap());
    for weak in [false, true] {
        let declaration = if weak { ".weak f" } else { ".globl f" };
        let bytes = assemble(dir, "user.o", &format!(".globl _start\n{declaration}\n_start: .quad f\n"));
        let user = parse(&bytes).unwrap();
        let row = user.relas[0].symbol;
        for case in 0usize..64 {
            let ranks = [case & 3, (case >> 2) & 3, (case >> 4) & 3];
            let mut bindings = Bindings::default();
            bindings.add(0, &user, &Default::default()).unwrap();
            let result = ranks
                .iter()
                .enumerate()
                .try_for_each(|(i, &rank)| bindings.add(i + 1, &choices[rank], &Default::default()))
                .and_then(|()| bindings.complete(false));
            let best = *ranks.iter().max().unwrap();
            if ranks.iter().filter(|&&rank| rank == 3).count() > 1 || best == 0 && !weak {
                assert!(matches!(result, Err(Contradiction(_))), "{ranks:?}");
                continue;
            }
            result.unwrap();
            let actual = bindings.target(0, row, user.symbols[row]).unwrap().map(|(file, _)| file);
            let expected = ranks.iter().position(|&r| r == best && r != 0).map(|i| i + 1);
            assert_eq!(actual, expected, "{ranks:?}, weak={weak}");
        }
    }
}
