#![cfg(target_os = "linux")]
use crate::support::assemble;
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use std::path::Path;
use std::process::{Command, Output};

fn link(dir: &Path, personality: &str, args: &[&str]) -> Output {
    Command::new(bald_as(dir, personality)).current_dir(dir).env("BALD_CACHE", "0").args(args).output().unwrap()
}

fn linked(dir: &Path, personality: &str, args: &[&str]) -> String {
    let out = link(dir, personality, args);
    assert!(out.status.success(), "bald as {personality} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// LLD 23 (`Writer.cpp` `buildSectionOrder`) classifies each
/// `--symbol-ordering-file` name it cannot place: `<file>: unable to order
/// discarded symbol: X` (its section was removed by `--gc-sections` or a
/// COMDAT/ICF decision), `unable to order absolute symbol`, `<dso>: unable to
/// order shared symbol`, `unable to order undefined symbol`, and
/// `symbol ordering file: no such symbol: X` only for names nothing mentions.
/// A gc-discarded name therefore warns (and `--fatal-warnings` fails the link).
#[test]
fn lld_symbol_ordering_warnings_classify_discarded_absolute_shared_and_undefined_names() {
    let scratch = TestDir::new();
    let dir = scratch.dir.path().to_path_buf();
    let main = assemble(
        &dir,
        "a",
        ".globl _start, keep, gone, absy\n.set absy, 0x1234\n\
         .section .text._start,\"ax\"\n_start: call keep\n call shfn@PLT\n ret\n\
         .section .text.keep,\"ax\"\nkeep: ret\n\
         .section .text.gone,\"ax\"\ngone: ret\n\
         .weak undefw\n.data\n.quad undefw\n",
    );
    let shared = assemble(&dir, "s", ".globl shfn\n.text\nshfn: ret\n");
    linked(&dir, "ld.lld", &["-shared", shared.to_str().unwrap(), "-o", "libs.so"]);
    std::fs::write(dir.join("ord.txt"), "keep\ngone\nabsy\nshfn\nundefw\nnosuch\n").unwrap();
    let stderr = linked(
        &dir,
        "ld.lld",
        &[main.to_str().unwrap(), "libs.so", "--gc-sections", "--symbol-ordering-file=ord.txt", "-o", "out"],
    );
    for expected in [
        "unable to order discarded symbol: gone",
        "unable to order absolute symbol: absy",
        "libs.so: unable to order shared symbol: shfn",
        "unable to order undefined symbol: undefw",
        "symbol ordering file: no such symbol: nosuch",
    ] {
        assert!(stderr.contains(expected), "LLD 23 warns `{expected}`; bald printed:\n{stderr}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

fn entry_point(image: &Path) -> String {
    let out = Command::new("readelf").arg("-h").arg(image).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    text.lines().find_map(|line| line.trim().strip_prefix("Entry point address:")).unwrap_or("").trim().to_owned()
}

/// GNU ld 2.44 and LLD 23 both honour an explicit entry (`-e` or
/// a script `ENTRY`) in a relocatable link: `ld -r b.o -e f` writes
/// `e_entry` = `f`'s offset (0x2 here, after two `nop`s) and
/// `ld -r b.o -e nosuch` warns "cannot find entry symbol nosuch; not
/// setting start address" (GNU and ld.lld alike).
#[test]
fn relocatable_link_honours_an_explicit_entry() {
    let scratch = TestDir::new();
    let dir = scratch.dir.path().to_path_buf();
    let obj = assemble(&dir, "b", ".text\nnop\nnop\n.globl f, g\nf: ret\ng: ret\n");
    let obj = obj.to_str().unwrap();
    std::fs::write(dir.join("en.ld"), "ENTRY(f)\n").unwrap();
    for personality in ["ld", "ld.lld"] {
        linked(&dir, personality, &["-r", obj, "-e", "f", "-o", "r.o"]);
        assert_eq!(entry_point(&dir.join("r.o")), "0x2", "{personality} -r -e f: e_entry is f (GNU ld 2.44, LLD 23)");
        linked(&dir, personality, &["-r", obj, "-T", "en.ld", "-o", "r2.o"]);
        assert_eq!(entry_point(&dir.join("r2.o")), "0x2", "{personality} -r with ENTRY(f): e_entry is f");
        for (flags, address) in [
            (&["-T", "en.ld", "-e", "g"][..], "0x3"),
            (&["--entry=g", "-T", "en.ld"], "0x3"),
            (&["--entry=g", "-T", "en.ld", "-e", "f"], "0x2"),
            (&["-e", "f", "-T", "en.ld", "--entry=g"], "0x3"),
        ] {
            let argv = [&["-r", obj][..], flags, &["-o", "picked.o"]].concat();
            linked(&dir, personality, &argv);
            assert_eq!(entry_point(&dir.join("picked.o")), address, "{personality} {flags:?}");
        }
        let stderr = linked(&dir, personality, &["-r", obj, "-e", "nosuch", "-o", "r3.o"]);
        assert!(
            stderr.contains("cannot find entry symbol nosuch; not setting start address"),
            "{personality} -r -e nosuch: GNU ld 2.44 and LLD 23 warn; bald printed: {stderr}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn partial_entry_uses_the_driver_section_address_and_a_defined_global() {
    let scratch = TestDir::new();
    let dir = scratch.dir.path();
    let obj = assemble(
        dir,
        "entries",
        ".text\n.globl start, f, absolute\n.byte 0\nstart: nop\nlocal: nop\nf: ret\nabsolute = 0x789\n.comm common,64,16\n",
    );
    std::fs::write(dir.join("address.ld"), "SECTIONS { . = 0x400000; .text : { *(.text) } }").unwrap();
    std::fs::write(dir.join("keep"), "start\n").unwrap();
    for (driver, gnu) in [("ld.bfd", true), ("ld.lld", false)] {
        for (flags, address, warn) in [
            (&[][..], if gnu { "0x400001" } else { "0x0" }, false),
            (&["-e", "f"], if gnu { "0x400003" } else { "0x3" }, false),
            (&["--retain-symbols-file=keep", "-e", "f"], if gnu { "0x400003" } else { "0x3" }, false),
            (&["-e", "absolute"], "0x789", false),
            (&["-e", "local"], "0x0", true),
            (&["-e", "common"], "0x0", gnu),
        ] {
            let args = [&["-r", "-T", "address.ld", obj.to_str().unwrap()][..], flags, &["-o", "out.o"]].concat();
            let stderr = linked(dir, driver, &args);
            assert_eq!(entry_point(&dir.join("out.o")), address, "{driver} {flags:?}");
            assert_eq!(stderr.contains("cannot find entry symbol"), warn, "{driver} {flags:?}: {stderr}");
            if flags.contains(&"--retain-symbols-file=keep") {
                let symbols = Command::new("readelf").args(["-Ws"]).arg(dir.join("out.o")).output().unwrap();
                assert!(symbols.status.success());
                let table = String::from_utf8(symbols.stdout).unwrap();
                assert!(table.lines().any(|line| line.split_whitespace().last() == Some("start")));
                assert!(!table.lines().any(|line| line.split_whitespace().last() == Some("f")));
            }
        }
    }
}

/// GNU ld writes ARM's internal value for the implicit `start`: a Thumb
/// function's mode bit clear (armelf.em restores it only for a named entry),
/// an odd data address as it is.
#[test]
fn partial_entry_clears_the_thumb_bit_of_an_implicit_arm_start() {
    let assembler = "arm-linux-gnueabihf-as";
    if Command::new(assembler).arg("--version").output().is_err() {
        return;
    }
    let scratch = TestDir::new();
    let dir = scratch.dir.path();
    let object = |name: &str, source: &str| {
        std::fs::write(dir.join(format!("{name}.s")), source).unwrap();
        let built =
            Command::new(assembler).current_dir(dir).args([&format!("{name}.s"), "-o", &format!("{name}.o")]).status();
        assert!(built.unwrap().success());
        format!("{name}.o")
    };
    let thumb = object(
        "thumb",
        ".syntax unified\n.thumb\n.text\nnop\nnop\n.global start\n.thumb_func\n.type start,%function\nstart:\nbx lr\n",
    );
    let data = object("data", ".data\n.global start\n.byte 1\nstart: .byte 2\n");
    for (args, address) in
        [(vec![thumb.as_str()], "0x4"), (vec![data.as_str()], "0x1"), (vec!["-e", "start", thumb.as_str()], "0x5")]
    {
        let args = [&["-r"][..], &args, &["-o", "out.o"]].concat();
        linked(dir, "ld.bfd", &args);
        assert_eq!(entry_point(&dir.join("out.o")), address, "{args:?}");
    }
}

/// LLD 23 warns "cannot find entry symbol _start; not setting
/// start address" whenever an entry was named explicitly, and a linker
/// script's `ENTRY(_start)` names it, so `ld.lld -shared a.o e.ld` (with
/// `e.ld` = `ENTRY(_start)`, no `_start` defined) warns, as does the same
/// link with a full `-T` script containing `ENTRY(_start)`. (GNU ld 2.44 is
/// silent there; bald's GNU personality matches GNU.)
#[test]
fn lld_shared_link_warns_about_a_missing_script_entry() {
    let scratch = TestDir::new();
    let dir = scratch.dir.path().to_path_buf();
    let obj = assemble(&dir, "a", ".text\n.globl f\nf: ret\n");
    std::fs::write(dir.join("e.ld"), "ENTRY(_start)\n").unwrap();
    std::fs::write(dir.join("f.ld"), "ENTRY(_start)\nSECTIONS { .text : { *(.text) } }\n").unwrap();
    for script in [&["e.ld"][..], &["-T", "f.ld"]] {
        let mut args = vec!["-shared", obj.to_str().unwrap()];
        args.extend_from_slice(script);
        args.extend_from_slice(&["-o", "out.so"]);
        let stderr = linked(&dir, "ld.lld", &args);
        assert!(
            stderr.contains("cannot find entry symbol _start; not setting start address"),
            "LLD 23 warns for {script:?}; bald printed: {stderr}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// GNU ld 2.44 (`plugin.c` `get_symbols`: `is_visible_from_outside`
/// is true for `bfd_link_relocatable`, so an IR definition no native input
/// references gets `LDPR_PREVAILING_DEF_IRONLY_EXP`) lets LLVMgold drop an
/// omittable `linkonce_odr` copy from a partial link's symbol table: for
/// `inline __attribute__((noinline)) int ilf(int)` used by `keep()`,
/// `clang++ -flto -r t.o` with GNU ld 2.44 writes `_Z3ilfi` LOCAL (`t`;
/// LLVMgold's resolution file shows `-r=t.o,_Z3ilfi,p`) and `_Z4keepi`
/// GLOBAL.
#[test]
fn gnu_partial_lto_link_lets_llvm_localize_an_omittable_inline_copy() {
    let scratch = TestDir::new();
    let dir = scratch.dir.path().to_path_buf();
    std::fs::write(
        dir.join("t.cc"),
        "inline __attribute__((noinline)) int ilf(int x) { return x * 3 + 1; }\nint keep(int x) { return ilf(x); }\n",
    )
    .unwrap();
    let compiled = Command::new("clang++")
        .args(["-O2", "-fPIC", "-flto", "-c", "t.cc", "-o", "t.o"])
        .current_dir(&dir)
        .status()
        .is_ok_and(|status| status.success());
    if !compiled {
        eprintln!("skipping: clang -flto / LLVMgold unavailable");
        return;
    }
    let ld = bald_as(&dir, "ld");
    let out = Command::new("clang++")
        .args(["-flto", "-r", "-nostdlib", "t.o", "-o", "tr.o"])
        .arg(format!("--ld-path={}", ld.display()))
        .env("BALD_CACHE", "0")
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(out.status.success(), "bald -r: {}", String::from_utf8_lossy(&out.stderr));
    let nm = Command::new("nm").arg("tr.o").current_dir(&dir).output().unwrap();
    let nm = String::from_utf8_lossy(&nm.stdout).into_owned();
    let binding =
        |name: &str| nm.lines().find(|line| line.ends_with(name)).and_then(|line| line.split_whitespace().nth(1));
    assert_eq!(binding(" _Z4keepi"), Some("T"), "{nm}");
    assert_eq!(binding(" _Z3ilfi"), Some("t"), "GNU ld 2.44 lets LLVMgold localize the inline copy:\n{nm}");
    let _ = std::fs::remove_dir_all(&dir);
}
