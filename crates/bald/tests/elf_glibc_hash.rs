//! Symbol and version hash collision cases from glibc's elf tests.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::with_bald;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, file: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(file);
    output_ok(
        with_bald("cc", t)
            .args(inputs)
            .args(flags)
            .arg("-Wl,-rpath,$ORIGIN")
            .current_dir(t.dir.path())
            .arg("-o")
            .arg(&image),
        &format!("link {file}"),
    );
    image
}

fn check(t: &mut TestDir, declarations: &str, calls: &str, libraries: &[PathBuf], count: usize) {
    let source = format!("#include <stdio.h>\n{declarations}\nint main(void) {{\n{calls}\nreturn 0;\n}}");
    let main = t.obj("main.c", &source, &["-fPIE"]);
    let objects = std::iter::once(main.as_path()).chain(libraries.iter().map(PathBuf::as_path)).collect::<Vec<_>>();
    let exe = link(t, "hash-check", &objects, &["-pie", "-Wl,-z,lazy"]);
    for bind_now in [false, true] {
        let mut command = Command::new(&exe);
        command.env_remove("LD_LIBRARY_PATH").env_remove("LD_BIND_NOW");
        if bind_now {
            command.env("LD_BIND_NOW", "1");
        }
        let output = output_ok(&mut command, "resolve colliding symbols");
        let actual = String::from_utf8(output.stdout).unwrap();
        let expected = (1..=count).map(|value| format!("{value}\n")).collect::<String>();
        assert_eq!(actual, expected, "LD_BIND_NOW={bind_now}");
    }
}

fn symbol_collisions(split: bool, hash_style: &str) {
    let mut t = TestDir::new();
    let names = include_str!("fixtures/glibc/hash_collisions.txt")
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| line.split_once(' ').unwrap())
        .collect::<Vec<_>>();
    let mut modules = [String::new(), String::new()];
    let mut declarations = String::new();
    let mut calls = String::new();
    for (index, &(symbol, dso)) in names.iter().enumerate() {
        let slot = usize::from(split && dso == "2");
        writeln!(modules[slot], "int {symbol}(void) {{ return {}; }}", index + 1).unwrap();
        writeln!(declarations, "extern int {symbol}(void);").unwrap();
        writeln!(calls, "printf(\"%d\\n\", {symbol}());").unwrap();
    }
    let mut libraries = Vec::new();
    for (index, source) in modules.iter().filter(|source| !source.is_empty()).enumerate() {
        let object = t.obj(&format!("module{index}.c"), source, &["-fPIC"]);
        let name = format!("module{index}.so");
        let dso = link(&t, &name, &[&object], &["-shared", &format!("-Wl,-soname,{name},--hash-style={hash_style}")]);
        let tags = readelf_stdout(&["-Wd"], &dso);
        assert_eq!(tags.contains("(GNU_HASH)"), hash_style != "sysv", "{tags}");
        assert_eq!(tags.contains("(HASH)"), hash_style != "gnu", "{tags}");
        libraries.push(dso);
    }
    check(&mut t, &declarations, &calls, &libraries, names.len());
}

macro_rules! cases {
    ($($test:ident: $split:literal, $style:literal;)*) => {
        $(
            #[test]
            fn $test() {
                symbol_collisions($split, $style);
            }
        )*
    };
}

cases! {
    tst_hash_collision1:      false, "both";
    tst_hash_collision1_gnu:  false, "gnu";
    tst_hash_collision1_sysv: false, "sysv";
    tst_hash_collision2:      true,  "both";
    tst_hash_collision2_gnu:  true,  "gnu";
    tst_hash_collision2_sysv: true,  "sysv";
}

#[test]
fn tst_hash_collision3() {
    let mut t = TestDir::new();
    let families = [
        ("foo", ["Hxxxyoa", "HxxxypQ", "HxxxyqA", "HxxxzaA", "Hxxxz_a"]),
        ("bar", ["Hxxxyob", "HxxxypR", "HxxxyqB", "HxxxzaB", "Hxxxz_b"]),
    ];
    let mut script = String::from("Base { local: *; };\n");
    let mut definitions = String::new();
    let mut declarations = String::new();
    let mut calls = String::new();
    for (family, (symbol, versions)) in families.iter().enumerate() {
        for (index, version) in versions.iter().enumerate() {
            let id = 5 * family + index + 1;
            writeln!(script, "{version} {{ global: {symbol}; }} Base;").unwrap();
            writeln!(definitions, "int f{id}(void) {{ return {id}; }}").unwrap();
            writeln!(definitions, "asm(\".symver f{id},{symbol}@{version}\");").unwrap();
            writeln!(declarations, "extern int ref{id}(void);").unwrap();
            writeln!(declarations, "asm(\".symver ref{id},{symbol}@{version}\");").unwrap();
            writeln!(calls, "printf(\"%d\\n\", ref{id}());").unwrap();
        }
    }
    std::fs::write(t.path("versions.map"), script).unwrap();
    let obj = t.obj("versions.c", &definitions, &["-fPIC"]);
    let dso = link(&t, "versions.so", &[&obj], &["-shared", "-Wl,-soname,versions.so,--version-script=versions.map"]);
    check(&mut t, &declarations, &calls, &[dso], 10);
}
