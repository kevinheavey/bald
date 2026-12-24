#![cfg(target_os = "linux")]
//! GNU `-w` and `--force-exe-suffix`, checked against GNU ld 2.44 and the
//! MinGW GNU ld.
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::available;
use std::process::{Command, Output};

const FLAVOR_ELF: &str = "ld.bfd";
const FLAVOR_PE: &str = "x86_64-w64-mingw32-ld";

fn link(t: &TestDir, flavor: &str, args: &[&str]) -> Output {
    let linker = bald_as(t.dir.path(), flavor);
    Command::new(&linker).env("BALD_CACHE", "0").current_dir(t.dir.path()).args(args).output().expect("run bald")
}

fn assemble(t: &TestDir, assembler: &str, name: &str, source: &str) {
    t.write(&format!("{name}.s"), source);
    let status = Command::new(assembler)
        .current_dir(t.dir.path())
        .args([&format!("{name}.s"), "-o", &format!("{name}.o")])
        .status()
        .expect("run as");
    assert!(status.success());
}

/// Files under `t`'s directory, other than the linkers and the fixtures.
fn outputs(t: &TestDir) -> Vec<String> {
    let mut names = Vec::new();
    let mut pending = vec![std::path::PathBuf::new()];
    while let Some(relative) = pending.pop() {
        for entry in std::fs::read_dir(t.dir.path().join(&relative)).unwrap() {
            let entry = entry.unwrap();
            let name = relative.join(entry.file_name());
            let text = name.to_string_lossy().into_owned();
            if entry.file_type().unwrap().is_dir() {
                if !text.contains(".bald-cache") {
                    pending.push(name);
                }
            } else if !text.ends_with(".s") && !text.ends_with(".o") && !matches!(&*text, FLAVOR_ELF | FLAVOR_PE) {
                names.push(text);
            }
        }
    }
    names.sort();
    names
}

/// GNU ld 2.44 (ldmain.c) writes the output under its own name, then copies
/// it to the name with `.exe` appended unless it already ends in `.exe` or
/// `.dll` in any case; a relocatable link makes no copy. The MinGW ld does the
/// same: `-o x` leaves both `x` and `x.exe`.
#[test]
fn force_exe_suffix_copies_the_output() {
    let t = TestDir::new();
    assemble(&t, "as", "s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let cases: &[(&[&str], &[&str])] = &[
        (&["-o", "x"], &["x", "x.exe"]),
        (&["-o", "x.exe"], &["x.exe"]),
        (&["-o", "x.EXE"], &["x.EXE"]),
        (&["-o", "x.dll"], &["x.dll"]),
        (&["-o", "x.ex"], &["x.ex", "x.ex.exe"]),
        (&["-o", "d/x"], &["d/x", "d/x.exe"]),
        (&[], &["a.out", "a.out.exe"]),
        (&["-r", "-o", "r"], &["r"]),
        (&["-shared", "-o", "lib.so"], &["lib.so", "lib.so.exe"]),
    ];
    for (args, expected) in cases {
        let _ = std::fs::remove_dir_all(t.path("d"));
        for name in outputs(&t) {
            std::fs::remove_file(t.path(&name)).unwrap();
        }
        std::fs::create_dir_all(t.path("d")).unwrap();
        let output = link(&t, FLAVOR_ELF, &[&["--force-exe-suffix", "s.o"][..], args].concat());
        assert!(output.status.success(), "{args:?}: {}", String::from_utf8_lossy(&output.stderr));
        assert_eq!(outputs(&t), *expected, "{args:?}");
    }
    let image = std::fs::read(t.path("lib.so")).unwrap();
    assert_eq!(std::fs::read(t.path("lib.so.exe")).unwrap(), image);
    if !available("x86_64-w64-mingw32-as") {
        eprintln!("skipping: the MinGW half: no x86_64-w64-mingw32-as");
        return;
    }
    for name in outputs(&t) {
        std::fs::remove_file(t.path(&name)).unwrap();
    }
    assemble(&t, "x86_64-w64-mingw32-as", "w", ".globl _start\n_start: ret\n");
    for (args, expected) in [
        (&["-o", "x"][..], &["x", "x.exe"][..]),
        (&["-o", "x.exe"], &["x.exe"]),
        (&[], &["a.exe"]),
        (&["--dll", "-o", "lib"], &["lib", "lib.exe"]),
    ] {
        for name in outputs(&t) {
            std::fs::remove_file(t.path(&name)).unwrap();
        }
        let output = link(&t, FLAVOR_PE, &[&["--force-exe-suffix", "w.o"][..], args].concat());
        assert!(output.status.success(), "{args:?}: {}", String::from_utf8_lossy(&output.stderr));
        assert_eq!(outputs(&t), *expected, "{args:?}");
    }
}

/// GNU `-w` sets only ld's `config.no_warnings`, which silences ld's own
/// `einfo` warnings ("cannot find entry symbol"). BFD prints its warnings
/// through its own handler, and `-w` leaves them on: an explicit or input
/// executable stack, an RWX LOAD segment, an allocated section in no segment.
/// `--fatal-warnings` still fails on them, unless `-w` comes after it or
/// `--noinhibit-exec` forces the output (GNU ld 2.44).
#[test]
fn gnu_no_warnings_leaves_bfd_warnings_on() {
    let t = TestDir::new();
    let note = ".section .note.GNU-stack,\"\",@progbits\n";
    assemble(&t, "as", "ok", &format!(".globl _start\n_start: ret\n{note}"));
    assemble(&t, "as", "noentry", &format!(".globl f\nf: ret\n{note}"));
    assemble(&t, "as", "xs", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"x\",@progbits\n");
    assemble(&t, "as", "wx", &format!(".globl _start\n_start: ret\n.section .wx,\"awx\",@progbits\n.byte 0\n{note}"));
    assemble(&t, "as", "foo", &format!(".globl _start\n_start: ret\n.section .foo,\"a\"\n.byte 1\n{note}"));
    t.write(
        "ph.t",
        "PHDRS { text PT_LOAD FILEHDR PHDRS; none PT_NOTE; }\n\
         SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) } :text .foo : { *(.foo) } :none }\n",
    );
    let cases: &[(&[&str], &str)] = &[
        (&["-z", "execstack", "--warn-execstack", "ok.o"], "enabling an executable stack"),
        (&["xs.o"], "requires executable stack"),
        (&["--warn-rwx-segments", "wx.o"], "RWX permissions"),
        (&["-T", "ph.t", "foo.o"], "allocated section `.foo' not in segment"),
    ];
    for &(args, text) in cases {
        for quiet in ["-w", "--no-warnings"] {
            let output = link(&t, FLAVOR_ELF, &[&[quiet, "-o", "out"][..], args].concat());
            assert!(output.status.success(), "{quiet} {args:?}");
            assert!(String::from_utf8_lossy(&output.stderr).contains(text), "{quiet} {args:?}");
            let output = link(&t, FLAVOR_ELF, &[&[quiet, "--fatal-warnings", "-o", "out"][..], args].concat());
            assert!(!output.status.success(), "{quiet} --fatal-warnings {args:?}");
            assert!(!t.path("out").exists(), "{quiet} --fatal-warnings {args:?}");
            let forced = [quiet, "--fatal-warnings", "--noinhibit-exec", "-o", "out"];
            let output = link(&t, FLAVOR_ELF, &[&forced[..], args].concat());
            assert!(output.status.success(), "{quiet} --fatal-warnings --noinhibit-exec {args:?}");
            let output = link(&t, FLAVOR_ELF, &[&["--fatal-warnings", quiet, "-o", "out"][..], args].concat());
            assert!(output.status.success(), "--fatal-warnings {quiet} {args:?}");
        }
    }
    for args in [&["-w"][..], &["-w", "--fatal-warnings"], &["--fatal-warnings", "-w"]] {
        let output = link(&t, FLAVOR_ELF, &[args, &["-o", "out", "noentry.o"]].concat());
        assert!(output.status.success(), "{args:?}");
        assert_eq!(String::from_utf8_lossy(&output.stderr), "", "{args:?}");
    }
}
