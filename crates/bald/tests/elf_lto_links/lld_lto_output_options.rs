#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! ld.lld LTO output options that Bald handled differently from LLD 23,
//! found in a fifth CLI audit. These are regression tests for open bugs:
//! each fails until its bug is fixed.

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_drivers::{CheckedCommand, command_in, scratch_dir};
use std::path::Path;
use std::process::Command;

const A: &str = "int bar(int);\nint foo(int x){int s=0;for(int i=0;i<x;i++)s+=i*bar(i);return s;}\n";
const B: &str = "int bar(int x){return x*3+1;}\n";

/// A fresh directory holding `a-<mode>.o` and `b-<mode>.o` built with
/// `clang -flto=<mode>`.
fn bitcode(mode: &str) -> Option<tempfile::TempDir> {
    if !tools_available(&["clang", "llvm-objdump"]) {
        return None;
    }
    let dir = tempfile::tempdir().unwrap();
    for (stem, source) in [("a", A), ("b", B)] {
        std::fs::write(dir.path().join(format!("{stem}.c")), source).unwrap();
        command_in("clang", dir.path())
            .args(["--target=x86_64-linux-gnu", "-fPIC", "-O2", &format!("-flto={mode}"), "-c"])
            .input_output(format!("{stem}.c"), format!("{stem}-{mode}.o"))
            .checked_as(stem);
    }
    Some(dir)
}

fn link(dir: &Path, args: &[&str]) {
    command_in(bald_as(dir, "ld.lld"), dir).args(args).checked_output();
}

/// `--lto-obj-path=op` names the native objects `op`, `op1`, `op2`, ...
/// (one per LTO task), with or without `--save-temps`. With `--save-temps`
/// Bald deleted all but `op`, taking them for LLVMgold's duplicate task
/// objects.
#[test]
fn obj_path_files_survive_save_temps() {
    for (mode, extra, names) in
        [("thin", &[][..], &["op", "op1", "op2"][..]), ("full", &["--lto-partitions=2"], &["op", "op1"])]
    {
        let Some(temporary) = bitcode(mode) else { return };
        let dir = temporary.path();
        let (a, b) = (format!("a-{mode}.o"), format!("b-{mode}.o"));
        let mut args = vec!["-shared", &a, &b, "-o", "out", "--lto-obj-path=op", "--save-temps"];
        args.extend_from_slice(extra);
        link(dir, &args);
        for name in names {
            assert!(dir.join(name).is_file(), "{mode}: no {name}");
        }
    }
}

/// `--lto-emit-llvm` writes the merged bitcode as the output, and
/// `--lto-emit-asm` writes `out.lto.s`, whether or not `--save-temps` is
/// also given; `--save-temps` keeps its stage files either way. Bald
/// passed LLVMgold one output type, so the last of them won: with
/// `--lto-emit-llvm --save-temps` the output was an ELF shared object (full
/// LTO) or not written at all (ThinLTO), and with `--lto-emit-asm
/// --save-temps` no stage files were kept.
#[test]
fn save_temps_combines_with_emit_llvm_and_emit_asm() {
    for mode in ["full", "thin"] {
        let Some(temporary) = bitcode(mode) else { return };
        let dir = temporary.path();
        let (a, b) = (format!("a-{mode}.o"), format!("b-{mode}.o"));
        link(dir, &["-shared", &a, &b, "-o", "out", "--lto-emit-llvm", "--save-temps"]);
        let bytes = std::fs::read(dir.join("out")).unwrap_or_else(|error| panic!("{mode}: out: {error}"));
        assert!(bytes.starts_with(b"BC\xc0\xde"), "{mode}: out is not bitcode: {:02x?}", &bytes[..4]);
        assert!(dir.join("out.0.0.preopt.bc").is_file(), "{mode}: --save-temps kept no stages");
    }
    let Some(temporary) = bitcode("full") else { return };
    let dir = temporary.path();
    link(dir, &["-shared", "a-full.o", "b-full.o", "-o", "out", "--lto-emit-asm", "--save-temps"]);
    assert!(dir.join("out.lto.s").is_file(), "no out.lto.s");
    assert!(dir.join("out.0.0.preopt.bc").is_file(), "--save-temps kept no stages beside --lto-emit-asm");
}

/// Index-only schedules ThinLTO modules and emits LLVM only for the regular
/// partition. Saving stages must not change which modules contribute to out.
#[test]
fn index_only_with_llvm_output() {
    for (a, b, jobs) in [("thin", "thin", "a-thin.o\nb-thin.o\n"), ("full", "full", ""), ("full", "thin", "b-thin.o\n")]
    {
        for save in [false, true] {
            let Some(temporary) = bitcode(a) else { return };
            let dir = temporary.path();
            if a != b {
                let thin = bitcode(b).unwrap();
                std::fs::copy(thin.path().join("b-thin.o"), dir.join("b-thin.o")).unwrap();
            }
            let (a, b) = (format!("a-{a}.o"), format!("b-{b}.o"));
            let mut args = vec!["-shared", &a, &b, "-o", "out", "--thinlto-index-only=jobs", "--lto-emit-llvm"];
            if save {
                args.push("--save-temps");
            }
            link(dir, &args);
            assert_eq!(std::fs::read_to_string(dir.join("jobs")).unwrap(), jobs);
            assert!(dir.join(format!("{b}.thinlto.bc")).is_file());
            assert_eq!(dir.join("out.0.0.preopt.bc").is_file(), save);
            if a == "a-thin.o" {
                assert!(!dir.join("out").exists(), "{args:?}");
            } else {
                let bytes = std::fs::read(dir.join("out")).unwrap();
                assert!(bytes.starts_with(b"BC\xc0\xde"), "{args:?}");
                if save {
                    assert_eq!(bytes, std::fs::read(dir.join("out.0.4.opt.bc")).unwrap());
                }
            }
        }
    }
}

/// `--lto-whole-program-visibility` lets a shared library's LTO devirtualize
/// (here: virtual constant propagation turns `a->f()` into a load). LLD
/// marks a `-shared` definition exported only when it is explicitly
/// exported; Bald's LLVMgold resolutions marked every one, which blocked
/// the visibility upgrade, so the call stayed indirect.
#[test]
fn shared_whole_program_visibility_devirtualizes() {
    bald_test_support_host_tools::skip_unless!(tools_available(&["clang++", "llvm-objdump"]));
    let dir = &scratch_dir();
    std::fs::write(
        dir.join("v.cc"),
        "struct A{virtual int f();};\nstruct B:A{int f() override;};\nint A::f(){return 1;}\n\
         int B::f(){return 2;}\nint call(A*a){return a->f();}\nA*make(){return new B;}\n",
    )
    .unwrap();
    command_in("clang++", dir)
        .args([
            "--target=x86_64-linux-gnu",
            "-fPIC",
            "-O2",
            "-flto",
            "-fwhole-program-vtables",
            "-c",
            "v.cc",
            "-o",
            "v.o",
        ])
        .checked_output();
    link(dir, &["-shared", "v.o", "-o", "out.so", "--lto-whole-program-visibility"]);
    let out = Command::new("llvm-objdump")
        .args(["-d", "--no-show-raw-insn", "--disassemble-symbols=_Z4callP1A"])
        .arg(dir.join("out.so"))
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!text.contains("jmp\t*") && !text.contains("jmpq\t*"), "the virtual call stayed indirect:\n{text}");
}
