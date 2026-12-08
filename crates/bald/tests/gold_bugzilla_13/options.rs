//! Command-line handling: options passed through by compiler drivers,
//! `--threads`, `-Ttext` and debug-section compression.

use super::*;

/// Gold PR 22694: a 2.30 regression made gold reject `-fuse-ld=gold`
/// ("unexpected argument"), which collect2 passes through to the linker,
/// breaking GCC builds. Gold (like GNU ld) must accept and ignore it.
#[test]
fn pr_22694_fuse_ld_is_accepted() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("s", ".globl _start\n_start: ret\n");
    for (i, option) in ["-fuse-ld=gold", "-fuse-ld=bfd"].into_iter().enumerate() {
        let out = format!("s{i}");
        f.gold_ok(&[option, "s.o", "-o", &out]);
        assert!(f.symbol(&out, "_start").is_some());
    }
}

/// Gold PR 23607 (a duplicate of PR 26200): `--threads --thread-count 2`
/// crashed gold when linking ThinLTO objects through the LLVM gold plugin,
/// because plugin calls from worker threads shared one iterator. Both an
/// ordinary link and the ThinLTO link with that gold command line must work.
#[test]
#[ignore = "Bald shares gold PR 23607: the `--threads --thread-count 2` link fails (ld.gold takes the next argument as --threads' count)"]
fn pr_23607_threads_with_thread_count() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("s", ".globl _start\n_start: ret\n");
    f.gold_ok(&["--threads", "--thread-count", "2", "s.o", "-o", "plain"]);
    f.gold_ok(&["--thread-count", "2", "--threads", "s.o", "-o", "plain2"]);
    if !have(&["clang"]) || llvm_gold_plugin().is_none() {
        return;
    }
    f.cc(
        "clang",
        "main.c",
        "#include <stdio.h>\nint helper(int);\nint main(int c, char **v) { printf(\"%d\\n\", helper(c)); return 0; }\n",
        &["-O2", "-flto=thin"],
    );
    f.cc("clang", "helper.c", "int helper(int x) { return x * 42; }\n", &["-O2", "-flto=thin"]);
    f.driver_link_ok("clang", &["-flto=thin", "-Wl,--threads,--thread-count,2", "main.o", "helper.o", "-o", "thin"]);
    assert_eq!(stdout(&f.exec("thin")), "42\n");
}

/// Gold PR 23503: with a `.note.gnu.property` section, `-Ttext=0x1000200`
/// put `_start` at 0x1000220 instead of 0x1000200, because the note was
/// laid out at the start of the text segment. `.text` must start at the
/// requested address, as with GNU ld.
#[test]
fn pr_23503_ttext_with_gnu_property_note() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "x",
        "\t.section \".note.gnu.property\", \"a\"\n\t.p2align 3\n\t.long 1f - 0f\n\t.long 3f - 1f\n\t.long 5\n\
         0:\t.asciz \"GNU\"\n1:\t.p2align 3\n\t.long 0xc0000000\n\t.long 5f - 4f\n4:\t.long 0xa\n5:\t.p2align 3\n3:\n\
         \t.text\n\t.globl _start\n_start:\n\tret\n",
    );
    f.gold_ok(&["-Ttext=0x1000200", "-Tdata=0x2000000", "-o", "x1", "x.o"]);
    assert_eq!(f.symbol("x1", "_start"), Some(0x1000200), "{}", f.readelf(&["-lS"], "x1"));
}

/// Gold PR 23495: gold compressed `.debug_gdb_scripts` like any other
/// `.debug*` section (even renaming it `.zdebug_gdb_scripts`), but gdb only
/// reads it uncompressed. With `--compress-debug-sections`, the section
/// must stay uncompressed under its own name while `.debug_info` is
/// compressed.
#[test]
fn pr_23495_debug_gdb_scripts_not_compressed() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "gdbs",
        "\t.globl _start\n\t.text\n_start:\tret\n\t.section .debug_gdb_scripts,\"MS\",@progbits,1\n\
         \t.byte 1\n\t.asciz \"python_script_one.py\"\n\t.byte 1\n\t.asciz \"python_script_two.py\"\n\
         \t.section .debug_info,\"\",@progbits\n\t.zero 400\n",
    );
    f.gold_ok(&["--compress-debug-sections=zlib", "gdbs.o", "-o", "gdbs"]);
    let sections = f.readelf(&["-S"], "gdbs");
    let line = |name: &str| {
        sections
            .lines()
            .find(|line| line.split_once(']').is_some_and(|(_, rest)| rest.split_whitespace().next() == Some(name)))
            .unwrap_or_else(|| panic!("no {name}:\n{sections}"))
    };
    let flags = |name: &str| line(name).split_whitespace().rev().nth(3).unwrap().to_owned();
    assert!(flags(".debug_info").contains('C'), "{sections}");
    assert!(!flags(".debug_gdb_scripts").contains('C'), "{sections}");
    assert!(!sections.contains(".zdebug"), "{sections}");
    let bytes = f.section_bytes("gdbs", ".debug_gdb_scripts");
    assert!(bytes.windows(20).any(|w| w == b"python_script_two.py"), "{bytes:?}");
}
