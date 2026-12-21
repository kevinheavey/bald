#![cfg(target_os = "linux")]
//! Symbol reports (`--cref`, `-y`, `-Map`) and raw images that Bald wrote
//! differently from GNU ld 2.44 and LLD 23, found in a fifth CLI audit.
//! These are regression tests for open bugs: each fails until its bug is
//! fixed.

use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, scratch_dir, write_fixture};
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::{Command, Output};

fn have_llvm_mc() -> bool {
    let found = Command::new("llvm-mc").arg("--version").output().is_ok();
    if !found {
        eprintln!("skipping: llvm-mc not installed");
    }
    found
}

fn assemble(dir: &Path, name: &str, source: &str, flags: &[&str]) {
    let src = write_fixture(dir.join(format!("{name}.s")), source);
    Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple=x86_64-linux-gnu"])
        .args(flags)
        .input_output(&src, dir.join(format!("{name}.o")))
        .checked_output();
}

fn link(dir: &Path, flavor: &str, args: &[&str]) -> Output {
    Command::new(bald_as(dir, flavor)).current_dir(dir).args(args).checked_output()
}

/// Standard output and standard error of `out`, without Bald's `bald: `
/// prefix (GNU ld prefixes its own name).
fn messages(out: &Output) -> Vec<String> {
    [&out.stdout, &out.stderr]
        .iter()
        .flat_map(|bytes| String::from_utf8_lossy(bytes).lines().map(str::to_owned).collect::<Vec<_>>())
        .map(|line| line.strip_prefix("bald: ").map(str::to_owned).unwrap_or(line))
        .collect()
}

#[test]
fn parallel_maps_keep_equal_address_aliases_in_order() {
    use std::fmt::Write;

    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    let mut source = String::from(".globl _start\n.text\n_start: ret\n");
    for i in 0..6001 {
        writeln!(source, ".section .text.f{i},\"ax\",@progbits\n.globl z{i}, a{i}, b{i}\nz{i}:\na{i}:\nb{i}: ret")
            .unwrap();
    }
    source.push_str(".globl _Z3fooi\n_Z3fooi: ret\n");
    assemble(dir, "many", &source, &[]);
    for flavor in ["ld.lld", "ld.bfd"] {
        let map = |workers: &str| {
            link(dir, flavor, &["many.o", "--cache=0", "--print-map", "--cref", "--demangle", workers, "-o", "out"])
                .stdout
        };
        let serial = map("--threads=1");
        let text = String::from_utf8_lossy(&serial);
        let (body, table) = text.split_once("Cross Reference Table").unwrap();
        assert!(body.lines().any(|line| line.ends_with(" z6000")));
        assert_eq!(cref_rows(table, "foo(int)"), ["many.o"]);
        assert_eq!(cref_rows(table, "z6000"), ["many.o"]);
        assert!(serial == map("--threads=4"), "{flavor} changed the map with four workers");
    }
}

#[test]
fn cref_repeated_objects_keep_each_drivers_reference_order() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(dir, "caller", ".data\n.quad target\n", &[]);
    assemble(dir, "other", ".data\n.quad target\n", &[]);
    assemble(dir, "def", ".globl _start,target\n_start: ret\ntarget: ret\n", &[]);
    for (flavor, expected) in
        [("ld.lld", vec!["def.o", "caller.o", "other.o"]), ("ld.bfd", vec!["def.o", "caller.o", "other.o", "caller.o"])]
    {
        let out = link(
            dir,
            flavor,
            &["caller.o", "caller.o", "other.o", "def.o", "caller.o", "--cref", "-y", "target", "-o", "out"],
        );
        let table = String::from_utf8_lossy(&out.stdout);
        assert_eq!(cref_rows(&table, "target"), expected, "{table}");
        let trace = if flavor == "ld.lld" { &out.stdout } else { &out.stderr };
        assert_eq!(String::from_utf8_lossy(trace).matches("reference to target").count(), 4);
    }
}

#[test]
fn cref_follows_the_map_once_in_each_destination() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(dir, "caller", ".data\n.quad target\n", &[]);
    assemble(dir, "def", ".globl _start,target\n_start: ret\ntarget: ret\n", &[]);
    for flavor in ["ld.lld", "ld.bfd"] {
        let run = |options: &[&str]| {
            let mut args = vec!["caller.o", "def.o", "--cache=0", "-o", "out"];
            args.extend_from_slice(options);
            link(dir, flavor, &args).stdout
        };
        let report = run(&["--cref"]);
        assert_eq!(cref_rows(&String::from_utf8_lossy(&report), "target"), ["def.o", "caller.o"]);
        let map = run(&["--print-map"]);
        assert!(!map.is_empty());
        let both = [map, report].concat();
        assert_eq!(run(&["--print-map", "--cref"]), both);
        assert!(run(&["-Map=app.map", "--cref"]).is_empty());
        assert_eq!(std::fs::read(dir.join("app.map")).unwrap(), both);
    }
}

/// A `--cref` table's rows for `symbol`: the definer first, then the
/// referencing files.
fn cref_rows(table: &str, symbol: &str) -> Vec<String> {
    let mut lines = table.lines().skip_while(|line| line.split_whitespace().next() != Some(symbol));
    let Some(first) = lines.next() else { return Vec::new() };
    let mut rows = vec![first.split_whitespace().last().unwrap_or_default().to_owned()];
    rows.extend(
        lines.take_while(|line| line.starts_with(' ') && !line.trim().is_empty()).map(|line| line.trim().to_owned()),
    );
    rows
}

/// `--cref` names the definition the link used first: GNU ld lists `q2.o`
/// (strong `foo`) before `q1.o` (weak `foo`), and LLD lists `k2.o` (the
/// larger common `cv`) first. Bald listed the first file in command-line
/// order that defined the symbol at all.
#[test]
fn cref_names_the_winning_definition_first() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(dir, "q1", ".globl _start\n_start: call foo\n ret\n.weak foo\nfoo: ret\n", &[]);
    assemble(dir, "q2", ".globl foo\nfoo: ret\n", &[]);
    let out = link(dir, "ld.bfd", &["q1.o", "q2.o", "--cref", "-o", "out"]);
    assert_eq!(cref_rows(&String::from_utf8_lossy(&out.stdout), "foo"), ["q2.o", "q1.o"]);

    assemble(dir, "k1", ".globl _start\n_start: ret\n.comm cv,8,8\n", &[]);
    assemble(dir, "k2", ".comm cv,16,8\n", &[]);
    link(dir, "ld.lld", &["k1.o", "k2.o", "--cref", "-Map=map", "-o", "out"]);
    let map = std::fs::read_to_string(dir.join("map")).unwrap();
    assert_eq!(cref_rows(&map, "cv"), ["k2.o", "k1.o"], "{map}");
}

/// With `--wrap=foo`, GNU ld's `--cref` and `-y` report the wrapped names:
/// `m.o`'s `call foo` is a reference to `__wrap_foo` and its `call
/// __real_foo` one to `foo`; there is no `__real_foo` row or line. Bald
/// reported the names as written in `m.o`.
#[test]
fn gnu_cref_and_trace_follow_wrap() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(dir, "m", ".globl _start\n_start: call foo\n call __real_foo\n ret\n", &[]);
    assemble(dir, "d", ".globl foo, __wrap_foo\nfoo: ret\n__wrap_foo: ret\n", &[]);
    let out = link(dir, "ld.bfd", &["m.o", "d.o", "--wrap=foo", "--cref", "-o", "out"]);
    let table = String::from_utf8_lossy(&out.stdout);
    assert!(cref_rows(&table, "__real_foo").is_empty(), "{table}");
    assert_eq!(cref_rows(&table, "__wrap_foo"), ["d.o", "m.o"], "{table}");
    let out = link(
        dir,
        "ld.bfd",
        &["m.o", "d.o", "--wrap=foo", "-y", "foo", "-y", "__wrap_foo", "-y", "__real_foo", "-o", "out"],
    );
    let lines = messages(&out);
    assert!(lines.iter().any(|line| line == "m.o: reference to __wrap_foo"), "{lines:#?}");
    assert!(!lines.iter().any(|line| line.contains("reference to __real_foo")), "{lines:#?}");
}

/// LLD traces each common of a traced symbol once, then the common the link
/// used: `k1.o: common definition of cv`, `k2.o: definition of cv` (the
/// larger). Bald printed a second "common definition" line and then named
/// `k1.o` as the definition.
#[test]
fn lld_trace_names_the_common_used() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(dir, "k1", ".globl _start\n_start: ret\n.comm cv,8,8\n", &[]);
    assemble(dir, "k2", ".comm cv,16,8\n", &[]);
    let out = link(dir, "ld.lld", &["k1.o", "k2.o", "-y", "cv", "-o", "out"]);
    assert_eq!(messages(&out), ["k1.o: common definition of cv", "k2.o: definition of cv"]);
}

/// GNU ld collects garbage only for ELF output: with `--oformat binary` it
/// keeps every section, so `.text.unused` (four `0xcc` bytes) starts the
/// image. Bald collected it, moving the code.
#[test]
fn gnu_raw_output_is_not_garbage_collected() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(
        dir,
        "g",
        ".section .text.unused,\"ax\"\nunused: .byte 0xcc,0xcc,0xcc,0xcc\n\
         .section .text.start,\"ax\"\n.globl _start\n_start: lea msg(%rip), %rax\n ret\n\
         .section .rodata.msg,\"a\"\nmsg: .asciz \"hi\"\n",
        &[],
    );
    link(dir, "ld.bfd", &["g.o", "--gc-sections", "--oformat", "binary", "-Ttext=0x1000", "-o", "b.bin"]);
    let image = std::fs::read(dir.join("b.bin")).unwrap();
    assert!(image.starts_with(&[0xcc; 4]), "{:02x?}", &image[..image.len().min(8)]);
}

/// `ld.lld -r --discard-none` keeps every local symbol, `.L` labels in
/// mergeable sections included; Bald dropped `.Lstr` (it kept it without
/// `-r`).
#[test]
fn lld_relocatable_discard_none_keeps_merge_section_labels() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(
        dir,
        "l",
        ".text\n.globl _start2\n_start2: ret\n.Llocal1: ret\nloc2: ret\n\
         .section .rodata.str1.1,\"aMS\",@progbits,1\n.Lstr: .asciz \"hi\"\n.data\n.L.x: .quad .Lstr\n",
        &["-save-temp-labels"],
    );
    link(dir, "ld.lld", &["-r", "--discard-none", "l.o", "-o", "out.o"]);
    let nm = Command::new("llvm-nm").arg(dir.join("out.o")).output().unwrap();
    let symbols = String::from_utf8_lossy(&nm.stdout);
    assert!(symbols.lines().any(|line| line.ends_with(" .Lstr")), "{symbols}");
}

/// LLD's `--wrap=foo` makes `__real_foo` stand for `foo`, so a shared
/// library's undefined `__real_foo` is satisfied by the executable's view
/// of `foo`; Bald reported "undefined reference: __real_foo ... referenced
/// by libw.so".
#[test]
fn lld_wrap_satisfies_a_shared_library_real_reference() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(dir, "lib", ".globl foo, __wrap_foo\nfoo: ret\n__wrap_foo: jmp __real_foo\n", &[]);
    assemble(dir, "main", ".globl _start\n_start: call foo\n ret\n", &[]);
    link(dir, "ld.lld", &["-shared", "lib.o", "-o", "libw.so"]);
    link(dir, "ld.lld", &["main.o", "libw.so", "--wrap=foo", "-o", "out"]);
}

/// GNU ld's map lists each symbol under the input section that defines it:
/// `.text g1.o`, `_start`, `s1`, then `.text g2.o`, `s2`, `s3`. Bald listed
/// every input section first and all the symbols after them, so a map
/// reader puts `_start` and `s1` in `g2.o`.
#[test]
fn gnu_map_lists_symbols_under_their_input_section() {
    skip_unless!(have_llvm_mc());
    let dir = &scratch_dir();
    assemble(dir, "g1", ".globl _start, s1\n_start: ret\ns1: ret\n", &[]);
    assemble(dir, "g2", ".globl s2, s3\ns2: ret\ns3: ret\n", &[]);
    link(dir, "ld.bfd", &["g1.o", "g2.o", "-Map=map", "-o", "out"]);
    let map = std::fs::read_to_string(dir.join("map")).unwrap();
    let lines: Vec<&str> = map.lines().collect();
    let line_of = |test: &dyn Fn(&str) -> bool| lines.iter().position(|line| test(line));
    let s1 = line_of(&|line| line.split_whitespace().last() == Some("s1") && line.contains("0x"));
    let g2 = line_of(&|line| line.trim_start().starts_with(".text") && line.ends_with("g2.o"));
    assert!(matches!((s1, g2), (Some(s1), Some(g2)) if s1 < g2), "{map}");
}
