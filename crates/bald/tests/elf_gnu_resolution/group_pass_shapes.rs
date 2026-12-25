#![cfg(target_os = "linux")]
//! Small links, reduced from random ones, where the pass of a group that
//! keeps an `--as-needed` library, or where a reference first meets a
//! COMMON, decides which archive members GNU ld extracts.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{readelf_stdout, sym_addr_opt};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_elf::elf_harness::bald_ld;
use std::path::PathBuf;
use std::process::Command;

/// Assembly for `spec`: pairs of a kind and a name. `+` defines data, `0`
/// zeroed data, `^` a function and `*` weak data; `=` is a COMMON; `-`
/// refers to the name and `?` does so weakly.
fn assembly(spec: &str, marker: &str) -> String {
    let mut source = format!(".section .note.GNU-stack,\"\",@progbits\n.data\n{marker}");
    let spec: Vec<char> = spec.chars().collect();
    for pair in spec.chunks(2) {
        let (kind, name) = (pair[0], pair[1]);
        let data = format!(".type {name},@object\n.size {name},8\n{name}:");
        source += &match kind {
            '+' => format!(".data\n.globl {name}\n{data} .quad 1\n"),
            '0' => format!(".bss\n.globl {name}\n{data} .zero 8\n"),
            '*' => format!(".data\n.weak {name}\n{data} .quad 1\n"),
            '^' => format!(".text\n.globl {name}\n.type {name},@function\n{name}: ret\n"),
            '=' => format!(".comm {name},8,8\n"),
            '-' => format!(".data\n.quad {name}\n"),
            '?' => format!(".data\n.weak {name}\n.quad {name}\n"),
            _ => unreachable!("{kind}"),
        };
    }
    source
}

/// Link `shape`: `[` and `]` delimit a group, `n` and `N` are `--as-needed`
/// and `--no-as-needed`, `x=y` is `--defsym=x=y`, `o(..)` is an object,
/// `so(..)` a library and `ar(..;..)` an archive. The result lists the members extracted, counted
/// through the archives, and the libraries kept.
fn link(shape: &str) -> String {
    let mut t = TestDir::x86_64().unwrap();
    let (mut arguments, mut members, mut libraries) = (Vec::<PathBuf>::new(), 0, 0);
    for (at, token) in shape.split(' ').enumerate() {
        let inner = || token.split_once('(').unwrap().1.trim_end_matches(')');
        arguments.push(match token {
            "[" => "--start-group".into(),
            "]" => "--end-group".into(),
            "n" => "--as-needed".into(),
            "N" => "--no-as-needed".into(),
            _ if token.starts_with("x=") => format!("--defsym={token}").into(),
            _ if token.starts_with("o(") => t.object(&format!("{at}.s"), &assembly(inner(), "")),
            _ if token.starts_with("so(") => {
                let object = t.object(&format!("{at}.s"), &assembly(inner(), ""));
                let library = t.path(&format!("l{libraries}"));
                let soname = format!("l{libraries}");
                libraries += 1;
                bald_ld()
                    .args(["-flavor", "ld.bfd", "-shared", "-soname", &soname, "-o"])
                    .args([&library, &object])
                    .checked_output();
                library
            }
            _ => {
                let mut objects = Vec::new();
                for spec in inner().split(';') {
                    let marker = format!(".globl m{members}\nm{members}: .quad 0\n");
                    objects.push(t.object(&format!("m{members}.s"), &assembly(spec, &marker)));
                    members += 1;
                }
                let archive = t.path(&format!("{at}.a"));
                Command::new("ar").arg("rcs").arg(&archive).args(objects).checked_output();
                archive
            }
        });
    }
    let image = t.path("image");
    uncached(bald_bfd_executable())
        .args(["--no-fork", "-e0", "-zmuldefs", "--unresolved-symbols=ignore-all", "-o"])
        .arg(&image)
        .args(&arguments)
        .checked_as(shape);
    let extracted = (0..members).map(|member| format!("m{member}"));
    let mut result: Vec<String> = extracted.filter(|name| sym_addr_opt(&image, name).is_some()).collect();
    let dynamic = readelf_stdout(&["-dW"], &image);
    let needed = dynamic.lines().filter(|line| line.contains("(NEEDED)"));
    result.extend(needed.map(|line| line.split(['[', ']']).nth(1).unwrap().to_owned()));
    result.join(" ")
}

fn check(shapes: &[(&str, &str)]) {
    if TestDir::x86_64().is_none() {
        return;
    }
    let results: Vec<String> = shapes.iter().map(|(shape, _)| link(shape)).collect();
    let results: Vec<_> = shapes.iter().zip(&results).map(|((shape, _), result)| (*shape, result.as_str())).collect();
    assert_eq!(results, shapes);
}

#[test]
fn a_library_a_later_pass_keeps_finds_the_group_read() {
    check(&[
        // `l1` defines `b`, which `l0` refers to, before the next pass.
        ("[ n so(+a-b) N ar(^b) so(-a+b) ]", "l0 l1"),
        ("[ n so(-a^b) N ar(^c;-c+a) so(^c-b) ]", "m1 l0 l1"),
        // `l1` is kept on the second pass, and the group defines `a` before
        // `l0` has another turn.
        ("[ n so(+a) so(-a+d) o(+a-d) ]", "l1"),
        ("[ n so(+a) so(-a+d) ar(+a+b;+c-d) o(-c) ]", "m0 m1 l1"),
        ("[ n so(+a) so(-a+d) ar(+c-d) ar(+a) o(-c) ]", "m0 m1 l1"),
        // The kept `l0` displaces the COMMON, so nothing upgrades it.
        ("o(-c-e) [ n so(+f) ar(-f=c;=f^e) ] ar(+f)", "m0 m1 l0"),
    ]);
}

/// The references an unneeded library's definition held back draw members in
/// where they stand, not after everything else.
#[test]
fn a_dropped_library_leaves_the_order_of_extraction_alone() {
    check(&[
        ("[ n so(^a) ] [ N so(-a) ar(-b^a;=b;-b^c;*b) o(-c) ]", "m0 m1 m2 l1"),
        ("n so(^a) [ N so(-a) so(-b) ] ar(-c^b;=d^a;-d^e;-e+c;*d)", "m0 m1 m2 m3 l1 l2"),
    ]);
}

/// The archive that extracted the member with the COMMON had passed its
/// definition by, but a later archive, or the next pass, still has one: the
/// variable would lose its initial value without it.
#[test]
fn a_common_takes_a_definition_from_a_later_archive() {
    check(&[
        ("so(0a) o(-b) ar(+a;+b=a) ar(+a)", "m1 m2 l0"),
        ("so(^a) o(-b) ar(+a;+b=a) ar(+a)", "m1 m2 l0"),
        ("[ so(0a) o(-b) ar(+a;+b=a) ar(+a) ]", "m1 m2 l0"),
        ("so(+a) o(-b) ar(+a;+b=a) ar(+a)", "m1 l0"),
        ("[ so(-a) ar(+b-c;=b=a;^b-d) ]", "m0 m1 l0"),
        ("[ o(-a) ar(+b-c) ar(=d^c;+a=b) ] ar(+e;+d=e;^e)", "m0 m1 m2 m3 m4"),
    ]);
}

/// `--defsym` asks for its target at its own place in a group: first the
/// archives after it, and those before it on the next pass.
#[test]
fn a_defsym_in_a_group_asks_from_its_own_place() {
    check(&[
        ("[ ar(+y) x=y ar(+y+e) ] o(-e) ar(+y+e)", "m1"),
        ("[ ar(+y) x=y ]", "m0"),
        ("[ ar(+y) ar(+z) x=y ar(+z) ] ar(+y)", "m0"),
        ("[ ar(+z) x=y ] ar(+y)", "m1"),
        // Another reference on the same pass finds the later archive first.
        ("o(-y) [ ar(+y) x=y ar(+y+e) ]", "m0"),
        // After a weak reference to its target, it asks for nothing.
        ("[ o(?y) ar(+y) x=y ar(+y) ] o(+y)", ""),
    ]);
}
