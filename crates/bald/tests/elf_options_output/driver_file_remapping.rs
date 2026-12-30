#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{clang_object, readelf_stdout};
use bald_test_support_drivers::{CheckedCommand, uncached_in};

fn link(t: &TestDir, lld: bool, flags: &[&str]) {
    let program = if lld { bald_as(t.dir.path(), "ld.lld") } else { bald_bfd_executable() };
    uncached_in(program, t.path("")).args(["--no-fork", "-o", "out"]).args(flags).checked_output();
}

#[test]
fn partial_private_flags_follow_first_input_even_when_empty() {
    let t = TestDir::new();
    for (first, second, expected) in
        [("a", "ae", "A"), ("ae", "a", "AE"), ("a", "aR", "A"), ("aR", "a", "AR"), ("", "e", "")]
    {
        clang_object(
            &t.path("x.s"),
            &format!(".section .s1,\"{first}\",@progbits\n.section .s2,\"{second}\",@progbits\n.byte 1\n"),
            &["--target=x86_64-linux-gnu"],
        );
        t.write("r.ld", "SECTIONS { .merged : { *(.s1) *(.s2) } }");
        link(&t, false, &["-r", "-T", "r.ld", "x.o"]);
        let text = readelf_stdout(&["-SW"], &t.path("out"));
        let row = text.lines().find(|l| l.contains(".merged ")).unwrap();
        let cols: Vec<_> = row.split_whitespace().collect();
        // Flags sit between entry size and link/info/alignment; no flags is an empty column.
        let flags =
            if cols[cols.len() - 4].chars().all(|c| c.is_ascii_alphabetic()) { cols[cols.len() - 4] } else { "" };
        assert_eq!(flags, expected, "{row}");
    }
}

#[test]
fn lld_remaps_driver_files_and_brands_freebsd() {
    let t = TestDir::new();
    clang_object(
        &t.path("x.s"),
        ".text\n.globl _start,foo,bar\n_start: ret\nfoo: ret\nbar: ret\n",
        &["--target=x86_64-linux-gnu"],
    );
    t.write("new.ld", "OUTPUT_FORMAT(elf64-x86-64-freebsd) SECTIONS { .text 0x700000 : { *(.text) } }");
    link(&t, true, &["missing.o", "-T", "new.ld", "--remap-inputs=missing.o=x.o"]);
    let header = readelf_stdout(&["-h"], &t.path("out"));
    assert!(header.contains("FreeBSD"), "{header}");
    assert!(header.contains("0x700000"), "{header}");
    t.write("new.map", "V2 { global: bar; local: *; };");
    t.write("rules", "missing.map=new.map\n");
    link(&t, true, &["-shared", "x.o", "--version-script=missing.map", "--remap-inputs-file=rules"]);
    let symbols = readelf_stdout(&["--dyn-syms"], &t.path("out"));
    assert!(symbols.contains("bar@@V2"), "{symbols}");
    assert!(!symbols.contains("foo"), "{symbols}");
    t.write("new.list", "{ bar; };");
    link(&t, true, &["-pie", "x.o", "--dynamic-list=missing.list", "--remap-inputs=*.list=new.list"]);
    let symbols = readelf_stdout(&["--dyn-syms"], &t.path("out"));
    assert!(symbols.contains("bar"), "{symbols}");
    assert!(!symbols.contains("foo"), "{symbols}");
}

/// A command-line remap can select the parent. ld.bfd searches its
/// DT_NEEDED names in the directories as they are on disk.
#[test]
fn gnu_remaps_the_named_library_but_not_its_dependencies() {
    let t = TestDir::new();
    for (name, code) in [
        ("child", ".globl provider\nprovider: ret"),
        ("wrong", ".globl other\nother: ret"),
        ("parent", ".globl caller\ncaller: jmp provider@PLT"),
        ("main", ".globl _start\n_start: jmp caller@PLT"),
    ] {
        clang_object(&t.path(&format!("{name}.s")), &format!(".text\n{code}\n"), &["--target=x86_64-linux-gnu"]);
    }
    for (dir, object) in [("early", "wrong.o"), ("late", "child.o")] {
        std::fs::create_dir(t.path(dir)).unwrap();
        link(&t, false, &["-shared", "-soname", "libchild.so", object]);
        std::fs::rename(t.path("out"), t.path(dir).join("libchild.so")).unwrap();
    }
    link(&t, false, &["-shared", "-soname", "parent.so", "parent.o", "late/libchild.so"]);
    std::fs::rename(t.path("out"), t.path("parent.so")).unwrap();

    let check = |rule: &str| {
        uncached_in(bald_bfd_executable(), t.path(""))
            .args(["--no-fork", "--no-allow-shlib-undefined", "-rpath-link=early:late", "-o", "out"])
            .args(["--remap-inputs=alias.so=parent.so", rule, "main.o", "alias.so"])
            .output()
            .unwrap()
    };
    let failed = check("--remap-inputs=early/libchild.so=late/libchild.so");
    let error = String::from_utf8_lossy(&failed.stderr);
    assert!(!failed.status.success() && error.contains("provider"), "{error}");

    std::fs::rename(t.path("early/libchild.so"), t.path("wrong.so")).unwrap();
    for candidate in ["early", "late"] {
        let linked = check(&format!("--remap-inputs={candidate}/libchild.so=wrong.so"));
        assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    }
}
